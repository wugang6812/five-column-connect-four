"""Deterministically emit all 68 C4W5.Compact.SG5Zero Lean 4 bank, shard, and main modules from sg5.py."""
import argparse
from functools import lru_cache
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sg5 import control, play


def low_bits(h: int) -> int:
    return (1 << h) - 1


def col_height16(x: int) -> int:
    return (x + 1).bit_length() - 1


def encode_col_word(word: str) -> int:
    h = len(word)
    bm = 0
    for r, ch in enumerate(word):
        if ch == "B":
            bm |= 1 << r
    return low_bits(h) + bm


def encode_key_word(s, q: int, d: int) -> int:
    h0_half = len(s[0]) // 2
    c1 = encode_col_word(s[1])
    c2 = encode_col_word(s[2])
    c3 = encode_col_word(s[3])
    c4 = encode_col_word(s[4])
    qbits = ((q >> 2) & 1) | (((q >> 3) & 1) << 1) | (((q >> 4) & 1) << 2)
    dbits = ((d >> 2) & 1) | (((d >> 4) & 1) << 1)
    qd = (qbits << 2) | dbits
    return (((((h0_half << 4) | c1) << 17 | c2) << 17 | c3) << 17 | c4) << 5 | qd


def decode_key(k: int):
    qd = k & 31
    k1 = k >> 5
    c4 = k1 & 131071
    k2 = k1 >> 17
    c3 = k2 & 131071
    k3 = k2 >> 17
    c2 = k3 & 131071
    k4 = k3 >> 17
    c1 = k4 & 15
    h0 = (k4 >> 4) << 1
    b0 = 170 & low_bits(h0)
    h1 = col_height16(c1)
    b1 = c1 - low_bits(h1)
    h2 = col_height16(c2)
    b2 = c2 - low_bits(h2)
    h3 = col_height16(c3)
    b3 = c3 - low_bits(h3)
    h4 = col_height16(c4)
    b4 = c4 - low_bits(h4)
    qbits = qd >> 2
    dbits = qd & 3
    q = ((qbits & 1) << 2) | (((qbits >> 1) & 1) << 3) | (((qbits >> 2) & 1) << 4)
    d = ((dbits & 1) << 2) | (((dbits >> 1) & 1) << 4)
    return [b0, b1, b2, b3, b4], [h0, h1, h2, h3, h4], q, d


def encode_key_bh(bs, hs, q: int, d: int) -> int:
    h0h = hs[0] >> 1
    c1 = low_bits(hs[1]) + bs[1]
    c2 = low_bits(hs[2]) + bs[2]
    c3 = low_bits(hs[3]) + bs[3]
    c4 = low_bits(hs[4]) + bs[4]
    qbits = ((q >> 2) & 1) | (((q >> 3) & 1) << 1) | (((q >> 4) & 1) << 2)
    dbits = ((d >> 2) & 1) | (((d >> 4) & 1) << 1)
    qd = (qbits << 2) | dbits
    return ((((((h0h << 4) | c1) << 17) | c2) << 17 | c3) << 17 | c4) << 5 | qd


def build_and_emit(out_dir: Path, N: int, M: int, stretch: bool, mod_prefix: str, block_size: int = 32, blocks_per_shard: int = 64):
    t0 = time.time()
    K = (8, 0, 7, 8, 7) if stretch else (8, 0, N + 1, N + 1, N + 1)
    size = (8, M, N, N, N)
    low = [0, N - M, 0, 0, 0]
    root = ("", "", "BWB", "W", "")

    def cell(i: int, r: int) -> int:
        return 1 << (17 * i + r)

    allMask = (1 << 85) - 1
    firstMask = sum(cell(i, K[i]) for i in (2, 3, 4)) if stretch else 0
    nonFirstMask = allMask ^ firstMask
    floorMask = sum(cell(i, 0) for i in (0, 2, 3, 4))
    even = [
        sum(cell(i, r) for r in range(low[i], size[i] + low[i], 2))
        if not low[i] % 2
        else sum(cell(i, r) for r in range(low[i] + 1, N, 2))
        for i in range(5)
    ]
    cells = [sum(cell(i, r) for r in range(low[i], low[i] + size[i])) for i in range(5)]
    odd = [cells[i] ^ even[i] for i in range(5)]

    W_set = set()
    B_per_D = []
    B_geom = {}
    Ds = list(range(0, 9, 2)) if stretch else [0]
    for D in Ds:
        H = N + D
        wall = "WB" * ((H - M - 1) // 2) + "B"
        black = set()
        geom = {}
        for x0 in range(2):
            for dy in (-1, 0, 1):
                for y0 in range(H):
                    if not (0 <= y0 + 3 * dy < H):
                        continue
                    L = tuple((x0 + j, y0 + j * dy) for j in range(4))
                    m, mayW, mayB, e0 = 0, True, True, False
                    for i, r in L:
                        if i == 1 and r < H - M:
                            mayW &= wall[r] == "W"
                            mayB &= wall[r] == "B"
                            e0 |= r == 0
                        elif (i == 0 and r >= 8) or (i >= 2 and K[i] <= r < K[i] + D):
                            mayB = False
                        else:
                            y = r - D if (i == 1 or (i >= 2 and r >= K[i] + D)) else r
                            m |= cell(i, y)
                    if mayW and m:
                        W_set.add((m, e0))
                    if mayB and m:
                        black.add(m)
                        geom.setdefault(m, []).append((x0, y0, dy))
        B_per_D.append(black)
        B_geom[D] = geom

    W = sorted(W_set)
    B_inter = sorted(set.intersection(*B_per_D))
    tl_specs = []
    for m in B_inter:
        found = None
        for x0, y0, dy in B_geom[0][m]:
            if all((x0, y0, dy) in B_geom[D][m] for D in Ds):
                found = (m, x0, y0, dy, False)
                break
            if all((x0, y0 + D, dy) in B_geom[D][m] for D in Ds):
                found = (m, x0, y0, dy, True)
                break
        assert found is not None
        tl_specs.append(found)

    B_vert = []
    for i in range(5):
        for r in range(low[i], low[i] + size[i] - 3):
            if i >= 2 and r < K[i] <= r + 3:
                continue
            isTop = (i == 1) or (i >= 2 and r >= K[i])
            B_vert.append((15 * cell(i, r), i, r, isTop))
    if M == 3:
        B_vert.append((cell(1, N - 3) | cell(1, N - 2), 1, N - 5, True))

    B_all = [x[0] for x in tl_specs] + [x[0] for x in B_vert]
    TAG_C, TAG_L, TAG_D = 76, 81, 116

    @lru_cache(None)
    def masks(i, a):
        w = sum(cell(i, r + low[i]) for r, x in enumerate(a) if x == "W")
        b = sum(cell(i, r + low[i]) for r, x in enumerate(a) if x == "B")
        nxt = cell(i, len(a) + low[i]) if len(a) < size[i] else 0
        return w, b, nxt

    def mask(s):
        a, b, c, d, e = (masks(i, x) for i, x in enumerate(s))
        return tuple(a[k] | b[k] | c[k] | d[k] | e[k] for k in range(3))

    def bad(s):
        if any("WWWW" in x for x in s):
            return True
        w, _, _ = mask(s)
        ex = w & (floorMask | w << 1) & ~firstMask
        return any((m & w == m) and (e0 or (ex & m)) for m, e0 in W)

    def moves(r, q, d, j):
        if j >= 2 and len(r[j]) == K[j]:
            yield r, q ^ (1 << j), d | (1 << j if j != 3 else 0)
            if q >> j & 1:
                return
        yield play(r, j, "B"), q, d

    @lru_cache(maxsize=150000)
    def stop_tag(s, q, d, fresh):
        w, b, nexts = mask(s)
        for idx, m in enumerate(B_all):
            if (m & b) == m:
                return 1 + idx
        if any(len(x) < size[i] and x.endswith("WWW") and len(x) != K[i] for i, x in enumerate(s)):
            return 0
        ex = (w | nexts) & (floorMask | w << 1) & ~firstMask
        danger = [m for m, e0 in W if not (m & b) and (e0 or (ex & m))]
        odds = [i for i in range(5) if (len(s[i]) + low[i] + (q >> i & 1)) % 2]

        def covers(z):
            return all(m & z & ~(b | w) for m in danger)

        for t in odds:
            if covers(even[t]):
                return TAG_C + t
        guard = sum(odd[i] for i in range(5) if i not in odds)
        for tlIdx, (m, _, _, _, _) in enumerate(tl_specs):
            u = m & ~b
            if not u or (u & w) or (u & (u - 1)):
                continue
            t = (u.bit_length() - 1) // 17
            if t in odds and (u & even[t]) and covers(guard | even[t] | (cells[t] & -u)):
                return TAG_L + tlIdx
        if stretch and (fresh or (b & cell(3, 7))):
            for pb, pivot in (((0, 7), (1, 9)) if fresh else ((0, 7),)):
                if pivot == 7 and not (b & cell(3, 7)):
                    continue
                for jb, j in ((0, 2), (1, 4)):
                    pending = []
                    for i in (2, 4):
                        use_gap = j == i or pivot == 9
                        v = cell(i, 8) if j == i else (0 if pivot == 9 else cell(i, 6))
                        if (v & w) or (use_gap and (d >> i & 1)):
                            break
                        if (v & ~b) or (use_gap and len(s[i]) <= 7):
                            pending.append(i)
                    else:
                        if not pending:
                            return TAG_D + (pb << 1) + jb
                        if len(pending) == 1 and pending[0] in odds and covers(guard | even[pending[0]]):
                            return TAG_D + (pb << 1) + jb
        return 0

    records = {}

    def visit(s, q=0, d=0):
        if (s, q, d) in records:
            return
        records[(s, q, d)] = None
        assert not bad(s) and s[0] == "WB" * (len(s[0]) // 2)
        col_hints = [0] * 5
        for i, x in enumerate(s):
            if len(x) == size[i]:
                col_hints[i] = 0
                continue
            if q >> i & 1:
                u = (play(s, i, "B"), q ^ (1 << i), d)
                tag = stop_tag(*u, False)
                col_hints[i] = (i << 14) | (tag << 7)
                if tag == 0:
                    visit(*u)
                continue
            r = play(s, i, "W")
            assert not bad(r)

            def outcomes(j):
                if len(r[j]) >= size[j]:
                    return []
                mv = list(moves(r, q, d, j))
                if j != i and i >= 2 and len(r[i]) == K[i]:
                    tags = []
                    for u in mv:
                        _, bb, _ = mask(u[0])
                        t = 0
                        for idx, m in enumerate(B_all):
                            if (m & bb) == m:
                                t = 1 + idx
                                break
                        if t == 0:
                            return []
                        tags.append((u, t))
                    return tags
                return [(u, stop_tag(*u, j == 3 and bool(q & 8))) for u in mv]

            chosen_j, chosen_a = None, None
            for j in (3, 2, 4, 1, 0):
                a = outcomes(j)
                if a and all(tag > 0 for _, tag in a):
                    chosen_j, chosen_a = j, a
                    break
            if chosen_j is None:
                chosen_j = control(N, M, s, q, d, i)
                chosen_a = outcomes(chosen_j)
                assert chosen_a
            tagA = chosen_a[0][1]
            tagB = chosen_a[1][1] if len(chosen_a) == 2 else 0
            col_hints[i] = (chosen_j << 14) | (tagA << 7) | tagB
            for u, tag in chosen_a:
                if tag == 0:
                    visit(*u)
        records[(s, q, d)] = tuple(col_hints)

    visit(root)
    key_map = {}
    for (s, q, d), ch in records.items():
        k = encode_key_word(s, q, d)
        assert k not in key_map
        hw = 0
        for i in range(5):
            hw |= ch[i] << (17 * i)
        key_map[k] = hw
    rows = sorted(key_map.items())
    root_key = encode_key_word(root, 0, 0)

    W0 = [m for m, e0 in W if e0]
    W1 = [m for m, e0 in W if not e0]

    num_blocks = (len(rows) + block_size - 1) // block_size
    block_path = [0] * num_blocks

    def assign_paths(lo, hi, path_bits, depth):
        if lo + 1 == hi:
            block_path[lo] = path_bits
            return
        mid = (lo + hi) // 2
        assign_paths(lo, mid, path_bits, depth + 1)
        assign_paths(mid, hi, path_bits | (1 << depth), depth + 1)

    assign_paths(0, num_blocks, 0, 0)

    key_to_out = {}
    for bi in range(num_blocks):
        chunk = rows[bi * block_size : (bi + 1) * block_size]
        p = block_path[bi]
        for slot, (k, _) in enumerate(chunk):
            out = 128 + ((p << 5) | slot)
            assert out < (1 << 18)
            key_to_out[k] = out

    def upgrade_hw(k, hw85):
        bs, hs, q, d = decode_key(k)
        hw195 = 0
        for i in range(5):
            h17 = (hw85 >> (17 * i)) & 131071
            if hs[i] == size[i]:
                h39 = 0
            elif (q >> i) & 1:
                tagA = (h17 >> 7) & 127
                if tagA == 0:
                    bs2, hs2 = bs[:], hs[:]
                    bs2[i] |= 1 << hs2[i]
                    hs2[i] += 1
                    outA = key_to_out[encode_key_bh(bs2, hs2, q ^ (1 << i), d)]
                else:
                    outA = tagA
                h39 = outA << 18
            else:
                j = (h17 >> 14) & 7
                tagA = (h17 >> 7) & 127
                tagB = h17 & 127
                bsW, hsW = bs[:], hs[:]
                hsW[i] += 1
                if j >= 2 and hsW[j] == K[j]:
                    qG = q ^ (1 << j)
                    dG = d | (1 << j) if j != 3 else d
                    outA = key_to_out[encode_key_bh(bsW, hsW, qG, dG)] if tagA == 0 else tagA
                    if ((q >> j) & 1) == 0:
                        if tagB == 0:
                            bsV, hsV = bsW[:], hsW[:]
                            bsV[j] |= 1 << hsV[j]
                            hsV[j] += 1
                            outB = key_to_out[encode_key_bh(bsV, hsV, q, d)]
                        else:
                            outB = tagB
                    else:
                        outB = 0
                else:
                    if tagA == 0:
                        bsV, hsV = bsW[:], hsW[:]
                        bsV[j] |= 1 << hsV[j]
                        hsV[j] += 1
                        outA = key_to_out[encode_key_bh(bsV, hsV, q, d)]
                    else:
                        outA = tagA
                    outB = 0
                h39 = (j << 36) | (outA << 18) | outB
            hw195 |= h39 << (39 * i)
        return hw195

    blocks = []
    for bi in range(num_blocks):
        chunk = rows[bi * block_size : (bi + 1) * block_size]
        bias = chunk[0][0]
        span = chunk[-1][0] - bias
        lr = max(2, span + 1)
        kp = 0
        hp = 0
        for idx, (k, hw85) in enumerate(chunk):
            kp += (k - bias) * (lr ** idx)
            hp |= upgrade_hw(k, hw85) << (195 * idx)
        blocks.append((len(chunk), lr, bias, kp, hp, chunk[0][0]))

    def emit_wAt(fn_name, W_list):
        out = [f"def {fn_name} : Nat → Nat → List Nat"]
        for i in range(5):
            for h in range(size[i]):
                bit = 1 << (17 * i + low[i] + h)
                ms = [m for m in W_list if m & bit]
                if ms:
                    out.append(f"  | {i}, {h} => [" + ", ".join(str(m) for m in ms) + "]")
        out.append("  | _, _ => []")
        return out

    lines_out = [
        "import C4W5.Compact.SG5Zero.Check",
        f"namespace C4W5.Compact.SG5Zero.{mod_prefix}",
        "open C4W5.Compact.SG5Zero",
        "",
    ]
    lines_out.extend(emit_wAt("wAt0Fn", W0))
    lines_out.append("")
    lines_out.extend(emit_wAt("wAt1Fn", W1))
    lines_out.extend([
        "",
        "def cfg : Cfg where",
        f"  N := {N}",
        f"  M := {M}",
        f"  stretch := {'true' if stretch else 'false'}",
        "  W0 := [" + ", ".join(str(m) for m in W0) + "]",
        "  W1 := [" + ", ".join(str(m) for m in W1) + "]",
        "  wAt0 := wAt0Fn",
        "  wAt1 := wAt1Fn",
        "  TL := [" + ", ".join(f"({m}, {x0}, {y0}, ({dy} : Int), {'true' if it else 'false'})" for m, x0, y0, dy, it in tl_specs) + "]",
        "  B := [" + ", ".join(str(m) for m in B_all) + "]",
        f"  nTL := {len(tl_specs)}",
        f"  nB := {len(B_all)}",
        f"  allMask := {allMask}",
        f"  floorMask := {floorMask}",
        f"  nonFirstMask := {nonFirstMask}",
        f"  even0 := {even[0]}",
        f"  even1 := {even[1]}",
        f"  even2 := {even[2]}",
        f"  even3 := {even[3]}",
        f"  even4 := {even[4]}",
        f"  odd0 := {odd[0]}",
        f"  odd1 := {odd[1]}",
        f"  odd2 := {odd[2]}",
        f"  odd3 := {odd[3]}",
        f"  odd4 := {odd[4]}",
        f"  cells0 := {cells[0]}",
        f"  cells1 := {cells[1]}",
        f"  cells2 := {cells[2]}",
        f"  cells3 := {cells[3]}",
        f"  cells4 := {cells[4]}",
        "",
    ])

    for bi, (cnt, lr, bias, kp, hp, first_k) in enumerate(blocks):
        lines_out.append(f"def blk{bi} : KeyBank := .block {cnt} {lr} {bias} {kp}")

    node_id = 0

    def build_tree(lo, hi):
        nonlocal node_id
        if lo + 1 == hi:
            return f"blk{lo}", blocks[lo][5]
        mid = (lo + hi) // 2
        lname, lmin = build_tree(lo, mid)
        rname, rmin = build_tree(mid, hi)
        name = f"nd{node_id}"
        node_id += 1
        lines_out.append(f"def {name} : KeyBank := .branch {rmin} {lname} {rname}")
        return name, lmin

    root_name, _ = build_tree(0, len(blocks))
    lines_out.append(f"def bank : KeyBank := {root_name}")
    lines_out.append(f"def rootKey : Nat := {root_key}")
    lines_out.append("theorem root_mem : Contains bank rootKey := mem_sound (by decide +kernel)")
    lines_out.append(f"end C4W5.Compact.SG5Zero.{mod_prefix}")

    out_dir.mkdir(parents=True, exist_ok=True)
    bank_file = out_dir / f"{mod_prefix}Bank.lean"
    bank_file.write_bytes(("\n".join(lines_out) + "\n").encode("utf-8"))

    shard_mods = []
    for si in range(0, len(blocks), blocks_per_shard):
        s_idx = si // blocks_per_shard
        s_mod = f"{mod_prefix}S{s_idx:02d}"
        shard_mods.append(s_mod)
        slines = [
            f"import C4W5.Compact.SG5Zero.{mod_prefix}Bank",
            f"namespace C4W5.Compact.SG5Zero.{mod_prefix}",
            "open C4W5.Compact.SG5Zero",
            "set_option maxHeartbeats 0",
        ]
        for bi in range(si, min(si + blocks_per_shard, len(blocks))):
            cnt, lr, bias, kp, hp, _ = blocks[bi]
            slines.append(
                f"theorem blk{bi}_ok : ∀ k, Contains blk{bi} k → RecOK cfg bank k :=\n"
                f"  checkBlock_sound (hintPayload := {hp}) (by decide +kernel)"
            )
        slines.append(f"end C4W5.Compact.SG5Zero.{mod_prefix}")
        (out_dir / f"{s_mod}.lean").write_bytes(("\n".join(slines) + "\n").encode("utf-8"))

    mlines = [f"import C4W5.Compact.SG5Zero.{sm}" for sm in shard_mods] + [
        f"namespace C4W5.Compact.SG5Zero.{mod_prefix}",
        "open C4W5.Compact.SG5Zero",
    ]
    node_id = 0

    def build_proof(lo, hi):
        nonlocal node_id
        if lo + 1 == hi:
            return f"blk{lo}_ok"
        mid = (lo + hi) // 2
        lp = build_proof(lo, mid)
        rp = build_proof(mid, hi)
        name = f"nd{node_id}_ok"
        node_id += 1
        mlines.append(f"theorem {name} : ∀ k, Contains nd{node_id - 1} k → RecOK cfg bank k := recOK_branch {lp} {rp}")
        return name

    top_p = build_proof(0, len(blocks))
    mlines.append(f"theorem bank_ok : ∀ k, Contains bank k → RecOK cfg bank k := {top_p}")
    mlines.append("#print axioms bank_ok")
    mlines.append(f"end C4W5.Compact.SG5Zero.{mod_prefix}")
    (out_dir / f"{mod_prefix}Main.lean").write_bytes(("\n".join(mlines) + "\n").encode("utf-8"))
    print(f"Emitted {mod_prefix}: {len(rows)} rows, {len(blocks)} blocks, {len(shard_mods)} shards ({time.time() - t0:.1f}s)")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    default_out = Path(__file__).resolve().parents[3] / "lean" / "C4W5" / "Compact" / "SG5Zero"
    ap.add_argument("--out", type=Path, default=default_out)
    out = ap.parse_args().out
    build_and_emit(out, 12, 1, False, "C0", block_size=32, blocks_per_shard=36)
    build_and_emit(out, 14, 1, True, "C1", block_size=32, blocks_per_shard=64)
    build_and_emit(out, 14, 3, False, "C2", block_size=32, blocks_per_shard=42)
    build_and_emit(out, 16, 3, True, "C3", block_size=32, blocks_per_shard=64)


if __name__ == "__main__":
    main()
