#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Zengoma_v2: Depth 1 逆駒得評価・最弱クラス将棋AI
Floodgate CSAモード & Render Web Service 対応版 (Python 3.8+ 標準ライブラリのみ)
"""

import argparse
import os
import random
import socket
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Dict, List, Optional, Tuple

# ==============================================================================
# 接続・プレイヤー設定 (環境変数またはCLI引数でも上書き可能)
# ==============================================================================
HOST = "wdoor.c.u-tokyo.ac.jp"
PORT = 4081
USERNAME = "Zengoma_v2"
GAMENAME = "floodgate-300-10F"
TRIP = "zengomayowaiyo"  # ※固有の文字列に変更してください(平文送信されます)

KEEP_ALIVE_INTERVAL = 40.0   # 待機中/対局中のKeep-Alive送信間隔(秒) ※30秒未満での連続送信禁止
RECONNECT_DELAY = 12.0       # 終局後・切断時の再接続待機秒数
PREFER_BLUNDER = True        # True: Depth1でも敵の利きに駒をタダ捨て・玉突撃を優先 / False: 純粋な駒割り反転のみ

# ==============================================================================
# 将棋の基本定数
# ==============================================================================
BLACK = 1   # 先手 (+)
WHITE = -1  # 後手 (-)

EMPTY = 0
FU, KY, KE, GI, KI, KA, HI, OU = 1, 2, 3, 4, 5, 6, 7, 8
TO, NY, NK, NG, UM, RY = 9, 10, 11, 12, 13, 14

PROMOTE_MAP = {FU: TO, KY: NY, KE: NK, GI: NG, KA: UM, HI: RY}
UNPROMOTE_MAP = {TO: FU, NY: KY, NK: KE, NG: GI, UM: KA, RY: HI}
HAND_PIECES = (HI, KA, KI, GI, KE, KY, FU)

PIECE_TO_CSA = {
    FU: "FU", KY: "KY", KE: "KE", GI: "GI", KI: "KI", KA: "KA", HI: "HI", OU: "OU",
    TO: "TO", NY: "NY", NK: "NK", NG: "NG", UM: "UM", RY: "RY",
}
CSA_TO_PIECE = {v: k for k, v in PIECE_TO_CSA.items()}

# 駒の基礎価値（駒得評価用）
PIECE_VALUES = {
    FU: 100, KY: 300, KE: 350, GI: 450, KI: 500, KA: 800, HI: 900, OU: 0,
    TO: 500, NY: 500, NK: 500, NG: 500, UM: 1000, RY: 1100,
}

# 各駒の1マス移動ベクトル (先手基準: df=筋の増減, dr=段の増減)
# CSA座標では 1筋が右・9筋が左 なので、先手の前方向は dr = -1
STEP_DIRS = {
    FU: ((0, -1),),
    KE: ((-1, -2), (1, -2)),
    GI: ((-1, -1), (0, -1), (1, -1), (-1, 1), (1, 1)),
    KI: ((-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (0, 1)),
    TO: ((-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (0, 1)),
    NY: ((-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (0, 1)),
    NK: ((-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (0, 1)),
    NG: ((-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (0, 1)),
    OU: ((-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)),
    UM: ((0, -1), (-1, 0), (1, 0), (0, 1)),       # 角スライド＋縦横1マス
    RY: ((-1, -1), (1, -1), (-1, 1), (1, 1)),    # 飛スライド＋斜め1マス
}

SLIDE_DIRS = {
    KY: ((0, -1),),
    KA: ((-1, -1), (1, -1), (-1, 1), (1, 1)),
    HI: ((0, -1), (0, 1), (-1, 0), (1, 0)),
    UM: ((-1, -1), (1, -1), (-1, 1), (1, 1)),
    RY: ((0, -1), (0, 1), (-1, 0), (1, 0)),
}

# Move型: (from_f, from_r, to_f, to_r, piece_type_before, promote)
Move = Tuple[int, int, int, int, int, bool]


def idx_of(f: int, r: int) -> int:
    return (r - 1) * 9 + (f - 1)


class ShogiBoard:
    def __init__(self) -> None:
        self.board: List[int] = [EMPTY] * 81
        self.hands: Dict[int, Dict[int, int]] = {
            BLACK: {pt: 0 for pt in HAND_PIECES},
            WHITE: {pt: 0 for pt in HAND_PIECES},
        }
        self.turn: int = BLACK
        self.move_count: int = 0
        self.history: Dict[Tuple, int] = {}
        self.reset_hirate()

    def clone(self) -> "ShogiBoard":
        nb = ShogiBoard.__new__(ShogiBoard)
        nb.board = self.board[:]
        nb.hands = {
            BLACK: self.hands[BLACK].copy(),
            WHITE: self.hands[WHITE].copy(),
        }
        nb.turn = self.turn
        nb.move_count = self.move_count
        nb.history = self.history  # 探索用cloneでは参照共有のみ(書き換えない)
        return nb

    def reset_hirate(self) -> None:
        hirate = [
            "P1-KY-KE-GI-KI-OU-KI-GI-KE-KY",
            "P2 * -HI *  *  *  *  * -KA * ",
            "P3-FU-FU-FU-FU-FU-FU-FU-FU-FU",
            "P4 *  *  *  *  *  *  *  *  * ",
            "P5 *  *  *  *  *  *  *  *  * ",
            "P6 *  *  *  *  *  *  *  *  * ",
            "P7+FU+FU+FU+FU+FU+FU+FU+FU+FU",
            "P8 * +KA *  *  *  *  * +HI * ",
            "P9+KY+KE+GI+KI+OU+KI+GI+KE+KY",
            "P+",
            "P-",
            "+",
        ]
        self.parse_csa_position(hirate)

    def position_key(self) -> Tuple:
        return (
            tuple(self.board),
            tuple(self.hands[BLACK][pt] for pt in HAND_PIECES),
            tuple(self.hands[WHITE][pt] for pt in HAND_PIECES),
            self.turn,
        )

    def parse_csa_position(self, lines: List[str], default_turn: int = BLACK) -> None:
        self.board = [EMPTY] * 81
        self.hands = {
            BLACK: {pt: 0 for pt in HAND_PIECES},
            WHITE: {pt: 0 for pt in HAND_PIECES},
        }
        self.turn = default_turn
        self.move_count = 0
        self.history = {}

        position_parsed = False
        for raw_line in lines:
            line = raw_line.rstrip("\r\n")
            if not line:
                continue
            if line.startswith("P") and len(line) >= 2 and line[1] in "123456789":
                r = int(line[1])
                body = line[2:].ljust(27)
                for i in range(9):
                    f = 9 - i
                    cell = body[i * 3: i * 3 + 3]
                    if cell[0] in ("+", "-"):
                        sign = BLACK if cell[0] == "+" else WHITE
                        pt = CSA_TO_PIECE[cell[1:3]]
                        self.board[idx_of(f, r)] = sign * pt
            elif line.startswith("P+") or line.startswith("P-"):
                sign = BLACK if line[1] == "+" else WHITE
                body = line[2:]
                for i in range(0, len(body), 4):
                    chunk = body[i: i + 4]
                    if len(chunk) == 4:
                        pt_str = chunk[2:4]
                        if pt_str in CSA_TO_PIECE:
                            self.hands[sign][CSA_TO_PIECE[pt_str]] += 1
            elif line in ("+", "-"):
                self.turn = BLACK if line == "+" else WHITE
                position_parsed = True
                key = self.position_key()
                self.history[key] = 1
            elif position_parsed and (line.startswith("+") or line.startswith("-")) and len(line) >= 7:
                move_str = line.split(",")[0]
                move = self.csa_to_move(move_str)
                self.push_move(move)

        if not position_parsed:
            key = self.position_key()
            self.history[key] = 1

    def find_king(self, side: int) -> Optional[Tuple[int, int]]:
        target = side * OU
        for i, p in enumerate(self.board):
            if p == target:
                return (i % 9 + 1, i // 9 + 1)
        return None

    def count_attacks(self, f: int, r: int, attacker: int) -> int:
        """マス (f, r) に attacker 側の駒の利きがいくつあるか正確に数える"""
        defender = -attacker
        cnt = 0

        # 1. 歩
        nr = r - defender
        if 1 <= nr <= 9 and self.board[idx_of(f, nr)] == attacker * FU:
            cnt += 1

        # 2. 桂
        nr = r - 2 * defender
        if 1 <= nr <= 9:
            for df in (-1, 1):
                nf = f + df
                if 1 <= nf <= 9 and self.board[idx_of(nf, nr)] == attacker * KE:
                    cnt += 1

        # 3. 銀
        for df, dr in STEP_DIRS[GI]:
            nf, nr = f + df, r + dr * defender
            if 1 <= nf <= 9 and 1 <= nr <= 9:
                if self.board[idx_of(nf, nr)] == attacker * GI:
                    cnt += 1

        # 4. 金・と・成香・成桂・成銀
        for df, dr in STEP_DIRS[KI]:
            nf, nr = f + df, r + dr * defender
            if 1 <= nf <= 9 and 1 <= nr <= 9:
                p = self.board[idx_of(nf, nr)]
                if p * attacker > 0 and abs(p) in (KI, TO, NY, NK, NG):
                    cnt += 1

        # 5. 玉
        for df, dr in STEP_DIRS[OU]:
            nf, nr = f + df, r + dr
            if 1 <= nf <= 9 and 1 <= nr <= 9:
                if self.board[idx_of(nf, nr)] == attacker * OU:
                    cnt += 1

        # 6. 馬の縦横1マス
        for df, dr in STEP_DIRS[UM]:
            nf, nr = f + df, r + dr
            if 1 <= nf <= 9 and 1 <= nr <= 9:
                if self.board[idx_of(nf, nr)] == attacker * UM:
                    cnt += 1

        # 7. 龍の斜め1マス
        for df, dr in STEP_DIRS[RY]:
            nf, nr = f + df, r + dr
            if 1 <= nf <= 9 and 1 <= nr <= 9:
                if self.board[idx_of(nf, nr)] == attacker * RY:
                    cnt += 1

        # 8. 香スライド
        nf, nr = f, r - defender
        while 1 <= nr <= 9:
            p = self.board[idx_of(nf, nr)]
            if p != EMPTY:
                if p == attacker * KY:
                    cnt += 1
                break
            nr -= defender

        # 9. 飛・龍スライド
        for df, dr in SLIDE_DIRS[HI]:
            nf, nr = f + df, r + dr
            while 1 <= nf <= 9 and 1 <= nr <= 9:
                p = self.board[idx_of(nf, nr)]
                if p != EMPTY:
                    if p in (attacker * HI, attacker * RY):
                        cnt += 1
                    break
                nf += df
                nr += dr

        # 10. 角・馬スライド
        for df, dr in SLIDE_DIRS[KA]:
            nf, nr = f + df, r + dr
            while 1 <= nf <= 9 and 1 <= nr <= 9:
                p = self.board[idx_of(nf, nr)]
                if p != EMPTY:
                    if p in (attacker * KA, attacker * UM):
                        cnt += 1
                    break
                nf += df
                nr += dr

        return cnt

    def is_in_check(self, side: int) -> bool:
        king_pos = self.find_king(side)
        if king_pos is None:
            return False
        return self.count_attacks(king_pos[0], king_pos[1], -side) > 0

    def apply_move_for_search(self, move: Move) -> "ShogiBoard":
        nb = self.clone()
        nb._execute_move(move)
        return nb

    def push_move(self, move: Move) -> None:
        self._execute_move(move)
        key = self.position_key()
        self.history[key] = self.history.get(key, 0) + 1

    def _execute_move(self, move: Move) -> None:
        ff, fr, tf, tr, pt, promote = move
        to_i = idx_of(tf, tr)
        if ff == 0:
            self.hands[self.turn][pt] -= 1
            self.board[to_i] = self.turn * pt
        else:
            captured = self.board[to_i]
            if captured != EMPTY:
                cap_pt = abs(captured)
                cap_pt = UNPROMOTE_MAP.get(cap_pt, cap_pt)
                self.hands[self.turn][cap_pt] += 1
            self.board[idx_of(ff, fr)] = EMPTY
            new_pt = PROMOTE_MAP[pt] if promote else pt
            self.board[to_i] = self.turn * new_pt
        self.turn = -self.turn
        self.move_count += 1

    def generate_legal_moves(self, check_uchifuzume: bool = True) -> List[Move]:
        candidates: List[Move] = []
        t = self.turn

        # 1. 盤上の駒移動
        for i, p in enumerate(self.board):
            if p * t <= 0:
                continue
            f = i % 9 + 1
            r = i // 9 + 1
            pt = abs(p)

            dests: List[Tuple[int, int]] = []
            if pt in STEP_DIRS:
                for df, dr in STEP_DIRS[pt]:
                    nf, nr = f + df, r + dr * t
                    if 1 <= nf <= 9 and 1 <= nr <= 9:
                        if self.board[idx_of(nf, nr)] * t <= 0:
                            dests.append((nf, nr))

            if pt in SLIDE_DIRS:
                for df, dr in SLIDE_DIRS[pt]:
                    nf, nr = f + df, r + dr * t
                    while 1 <= nf <= 9 and 1 <= nr <= 9:
                        target = self.board[idx_of(nf, nr)]
                        if target * t > 0:
                            break
                        dests.append((nf, nr))
                        if target != EMPTY:
                            break
                        nf += df
                        nr += dr * t

            can_prom = pt in PROMOTE_MAP
            for nf, nr in dests:
                in_zone = (r <= 3 or nr <= 3) if t == BLACK else (r >= 7 or nr >= 7)
                must_prom = False
                if t == BLACK:
                    if (pt in (FU, KY) and nr == 1) or (pt == KE and nr <= 2):
                        must_prom = True
                else:
                    if (pt in (FU, KY) and nr == 9) or (pt == KE and nr >= 8):
                        must_prom = True

                if can_prom and in_zone:
                    candidates.append((f, r, nf, nr, pt, True))
                    if not must_prom:
                        candidates.append((f, r, nf, nr, pt, False))
                else:
                    candidates.append((f, r, nf, nr, pt, False))

        # 2. 駒打ち
        opp_king = self.find_king(-t)
        for pt in HAND_PIECES:
            if self.hands[t][pt] <= 0:
                continue
            for f in range(1, 10):
                if pt == FU:
                    if any(self.board[idx_of(f, rr)] == t * FU for rr in range(1, 10)):
                        continue
                for r in range(1, 10):
                    if self.board[idx_of(f, r)] != EMPTY:
                        continue
                    if t == BLACK:
                        if (pt in (FU, KY) and r == 1) or (pt == KE and r <= 2):
                            continue
                    else:
                        if (pt in (FU, KY) and r == 9) or (pt == KE and r >= 8):
                            continue

                    if check_uchifuzume and pt == FU and opp_king is not None:
                        if opp_king == (f, r - t):
                            test_b = self.apply_move_for_search((0, 0, f, r, FU, False))
                            if len(test_b.generate_legal_moves(check_uchifuzume=False)) == 0:
                                continue

                    candidates.append((0, 0, f, r, pt, False))

        # 3. 王手放置を除外
        legal: List[Move] = []
        for mv in candidates:
            nb = self.apply_move_for_search(mv)
            if not nb.is_in_check(t):
                legal.append(mv)
        return legal

    def move_to_csa(self, move: Move) -> str:
        ff, fr, tf, tr, pt, promote = move
        sign = "+" if self.turn == BLACK else "-"
        after_pt = PROMOTE_MAP[pt] if promote else pt
        return f"{sign}{ff}{fr}{tf}{tr}{PIECE_TO_CSA[after_pt]}"

    def csa_to_move(self, csa: str) -> Move:
        ff = int(csa[1])
        fr = int(csa[2])
        tf = int(csa[3])
        tr = int(csa[4])
        after_pt = CSA_TO_PIECE[csa[5:7]]
        if ff == 0:
            return (0, 0, tf, tr, after_pt, False)
        before_pt = abs(self.board[idx_of(ff, fr)])
        promote = (before_pt != after_pt)
        return (ff, fr, tf, tr, before_pt, promote)


# ==============================================================================
# Zengoma_v2 思考エンジン (Depth 1 & 駒得の逆)
# ==============================================================================
def evaluate_board_reverse(board: ShogiBoard, my_turn: int) -> float:
    """
    my_turn 視点での静的評価関数（大きいほど AI にとって「良い＝最弱」な手）。
    基本思想: 駒得の逆 (-material)
    """
    material = 0.0

    for p in board.board:
        if p == EMPTY:
            continue
        val = PIECE_VALUES[abs(p)]
        if p * my_turn > 0:
            material += val
        else:
            material -= val

    for pt in HAND_PIECES:
        material += board.hands[my_turn][pt] * PIECE_VALUES[pt] * 1.05
        material -= board.hands[-my_turn][pt] * PIECE_VALUES[pt] * 1.05

    score = -material

    if PREFER_BLUNDER:
        for i, p in enumerate(board.board):
            if p * my_turn <= 0:
                continue
            pt = abs(p)
            if pt == OU:
                continue
            f = i % 9 + 1
            r = i // 9 + 1
            opp_atk = board.count_attacks(f, r, -my_turn)
            if opp_atk > 0:
                my_def = board.count_attacks(f, r, my_turn)
                val = PIECE_VALUES[pt]
                if my_def == 0:
                    score += val * 0.60
                else:
                    score += val * 0.20

        my_king = board.find_king(my_turn)
        if my_king is not None:
            kf, kr = my_king
            advance = (9 - kr) if my_turn == BLACK else (kr - 1)
            score += advance * 3.0
            score += board.count_attacks(kf, kr, -my_turn) * 15.0
            for df, dr in STEP_DIRS[OU]:
                nf, nr = kf + df, kr + dr
                if 1 <= nf <= 9 and 1 <= nr <= 9:
                    score += board.count_attacks(nf, nr, -my_turn) * 4.0
                    score -= board.count_attacks(nf, nr, my_turn) * 2.0

    return score


def select_best_move(board: ShogiBoard) -> Optional[Move]:
    legal_moves = board.generate_legal_moves()
    if not legal_moves:
        return None

    my_turn = board.turn

    non_rep_moves: List[Move] = []
    for mv in legal_moves:
        nb = board.apply_move_for_search(mv)
        if board.history.get(nb.position_key(), 0) < 3:
            non_rep_moves.append(mv)
    search_moves = non_rep_moves if non_rep_moves else legal_moves

    best_score = -1e18
    best_moves: List[Move] = []

    for mv in search_moves:
        nb = board.apply_move_for_search(mv)
        sc = evaluate_board_reverse(nb, my_turn)
        if sc > best_score + 1e-9:
            best_score = sc
            best_moves = [mv]
        elif abs(sc - best_score) <= 1e-9:
            best_moves.append(mv)

    return random.choice(best_moves)


# ==============================================================================
# CSA クライアント (Floodgate CSAモード用)
# ==============================================================================
class CSAClient:
    def __init__(self, host: str, port: int, username: str, password: str) -> None:
        self.host = host
        self.port = port
        self.username = username
        self.password = password
        self.sock: Optional[socket.socket] = None
        self.recv_buf = ""
        self.line_queue: List[str] = []
        self.last_send = 0.0

    def connect(self) -> None:
        self.sock = socket.create_connection((self.host, self.port), timeout=1.0)
        self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)
        self.recv_buf = ""
        self.line_queue = []
        self.last_send = time.monotonic()

    def close(self) -> None:
        if self.sock is not None:
            try:
                self.sock.close()
            except OSError:
                pass
            self.sock = None

    def send_line(self, line: str) -> None:
        assert self.sock is not None
        payload = (line + "\n").encode("ascii")
        self.sock.sendall(payload)
        self.last_send = time.monotonic()
        if line:
            print(f"[SEND] {line}", flush=True)

    def maybe_keep_alive(self) -> None:
        if self.sock is not None and (time.monotonic() - self.last_send >= KEEP_ALIVE_INTERVAL):
            self.sock.sendall(b"\n")
            self.last_send = time.monotonic()

    def read_line(self) -> str:
        assert self.sock is not None
        while not self.line_queue:
            self.maybe_keep_alive()
            try:
                chunk = self.sock.recv(4096)
            except (socket.timeout, TimeoutError):
                continue
            if not chunk:
                raise ConnectionError("Server closed connection")
            self.recv_buf += chunk.decode("ascii", errors="replace")
            while "\n" in self.recv_buf:
                line, self.recv_buf = self.recv_buf.split("\n", 1)
                self.line_queue.append(line.rstrip("\r"))
        line = self.line_queue.pop(0)
        if line:
            print(f"[RECV] {line}", flush=True)
        return line

    def play_one_session(self) -> bool:
        self.connect()
        print(f"[INFO] Connected to {self.host}:{self.port}", flush=True)

        self.send_line(f"LOGIN {self.username} {self.password}")
        while True:
            resp = self.read_line()
            if resp == f"LOGIN:{self.username} OK":
                print(f"[INFO] Logged in as {self.username}. Waiting for next match...", flush=True)
                break
            if resp == "LOGIN:incorrect":
                print("[ERROR] Login rejected (LOGIN:incorrect). Check username/password.", flush=True)
                return False

        while True:
            line = self.read_line()
            if line == "BEGIN Game_Summary":
                summary_lines: List[str] = []
                while True:
                    sline = self.read_line()
                    if sline == "END Game_Summary":
                        break
                    summary_lines.append(sline)

                my_turn, game_id, max_moves, board = self._parse_game_summary(summary_lines)
                self.send_line("AGREE" if not game_id else f"AGREE {game_id}")

                started = False
                while True:
                    rline = self.read_line()
                    if rline.startswith("START:"):
                        started = True
                        break
                    if rline.startswith("REJECT:"):
                        print("[INFO] Game rejected before start.", flush=True)
                        break

                if not started:
                    continue

                self._game_loop(board, my_turn, max_moves)

                try:
                    self.send_line("LOGOUT")
                except OSError:
                    pass
                return True

    def _parse_game_summary(self, lines: List[str]) -> Tuple[int, str, Optional[int], ShogiBoard]:
        my_turn = BLACK
        to_move = BLACK
        game_id = ""
        max_moves: Optional[int] = None
        pos_lines: List[str] = []
        in_pos = False

        for line in lines:
            if line == "BEGIN Position":
                in_pos = True
                continue
            if line == "END Position":
                in_pos = False
                continue
            if in_pos:
                pos_lines.append(line)
                continue
            if line.startswith("Your_Turn:"):
                my_turn = BLACK if line.split(":", 1)[1].strip() == "+" else WHITE
            elif line.startswith("To_Move:"):
                to_move = BLACK if line.split(":", 1)[1].strip() == "+" else WHITE
            elif line.startswith("Game_ID:"):
                game_id = line.split(":", 1)[1].strip()
            elif line.startswith("Max_Moves:"):
                try:
                    max_moves = int(line.split(":", 1)[1].strip())
                except ValueError:
                    pass

        board = ShogiBoard()
        if pos_lines:
            board.parse_csa_position(pos_lines, default_turn=to_move)
        return my_turn, game_id, max_moves, board

    def _game_loop(self, board: ShogiBoard, my_turn: int, max_moves: Optional[int]) -> None:
        print(f"[INFO] Game started! My turn: {'BLACK(+)' if my_turn == BLACK else 'WHITE(-)'}", flush=True)

        if board.turn == my_turn:
            self._think_and_send(board)

        while True:
            line = self.read_line()
            if not line or line.startswith("'"):
                continue

            if line.startswith("+") or line.startswith("-"):
                move_part = line.split(",", 1)[0]
                move = board.csa_to_move(move_part)
                board.push_move(move)

                if board.turn == my_turn:
                    # 4回目千日手または最大手数到達なら、サーバからの終局通知を待つ
                    if board.history.get(board.position_key(), 0) >= 4:
                        continue
                    if max_moves is not None and board.move_count >= max_moves:
                        continue
                    self._think_and_send(board)
            elif line.startswith("%"):
                continue
            elif line in ("#WIN", "#LOSE", "#DRAW", "#CENSORED"):
                print(f"[INFO] Game finished with result: {line}", flush=True)
                return
            elif line.startswith("#"):
                print(f"[INFO] Game end reason: {line}", flush=True)

    def _think_and_send(self, board: ShogiBoard) -> None:
        mv = select_best_move(board)
        if mv is None:
            self.send_line("%TORYO")
        else:
            self.send_line(board.move_to_csa(mv))


# ==============================================================================
# Render Web Service 用 簡易ヘルスチェックHTTPサーバー
# ==============================================================================
class HealthHandler(BaseHTTPRequestHandler):
    def do_GET(self) -> None:
        self.send_response(200)
        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.end_headers()
        self.wfile.write(b"Zengoma_v2 is running")

    def do_HEAD(self) -> None:
        self.send_response(200)
        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.end_headers()

    def log_message(self, format: str, *args) -> None:
        pass  # HTTPアクセスログを抑制


def start_health_server() -> None:
    port = int(os.environ.get("PORT", "10000"))
    server = ThreadingHTTPServer(("0.0.0.0", port), HealthHandler)
    t = threading.Thread(target=server.serve_forever, daemon=True)
    t.start()
    print(f"[INFO] Health check HTTP server listening on 0.0.0.0:{port}", flush=True)


# ==============================================================================
# ローカル自己対局テスト (--test で実行可能)
# ==============================================================================
def run_self_test(max_moves: int = 512) -> None:
    print("[TEST] Running local Zengoma_v2 vs Zengoma_v2 self-play...", flush=True)
    b = ShogiBoard()
    for _ in range(max_moves):
        mv = select_best_move(b)
        if mv is None:
            winner = "WHITE(-)" if b.turn == BLACK else "BLACK(+)"
            print(f"[TEST] Mated in {b.move_count} moves! Winner: {winner}")
            return
        csa = b.move_to_csa(mv)
        assert b.csa_to_move(csa) == mv, f"Roundtrip mismatch: {csa}"
        b.push_move(mv)
        if b.move_count <= 20 or b.move_count % 50 == 0:
            print(f"  Move {b.move_count:3d}: {csa}")
        if b.history.get(b.position_key(), 0) >= 4:
            print(f"[TEST] Repetition draw in {b.move_count} moves.")
            return
    print(f"[TEST] Reached max moves ({max_moves}).")


def main() -> None:
    parser = argparse.ArgumentParser(description="Zengoma_v2 Floodgate CSA Client")
    parser.add_argument("--host", default=os.environ.get("ZENGOMA_HOST", HOST))
    parser.add_argument("--port", type=int, default=int(os.environ.get("ZENGOMA_PORT", str(PORT))))
    parser.add_argument("--user", default=os.environ.get("ZENGOMA_USER", USERNAME))
    parser.add_argument("--gamename", default=os.environ.get("ZENGOMA_GAMENAME", GAMENAME))
    parser.add_argument("--trip", default=os.environ.get("ZENGOMA_TRIP", TRIP))
    parser.add_argument("--test", action="store_true", help="Run local self-play test without connecting")
    args = parser.parse_args()

    if args.test:
        run_self_test()
        return

    if args.trip == "change_this_to_your_unique_trip":
        print(
            "[WARN] デフォルトの trip が使用されています。環境変数 ZENGOMA_TRIP または --trip で固有文字列を設定してください。",
            file=sys.stderr,
            flush=True,
        )

    # Render の Web Service ポート検出用HTTPサーバーを起動
    start_health_server()

    password = f"{args.gamename},{args.trip}"

    while True:
        client = CSAClient(args.host, args.port, args.user, password)
        try:
            should_continue = client.play_one_session()
            if not should_continue:
                break
        except KeyboardInterrupt:
            print("\n[INFO] Interrupted by user. Exiting...", flush=True)
            break
        except Exception as e:
            print(f"[WARN] Connection/Runtime error: {e}", flush=True)
        finally:
            client.close()

        print(f"[INFO] Reconnecting in {RECONNECT_DELAY} seconds...", flush=True)
        try:
            time.sleep(RECONNECT_DELAY)
        except KeyboardInterrupt:
            print("\n[INFO] Interrupted by user. Exiting...", flush=True)
            break


if __name__ == "__main__":
    main()
