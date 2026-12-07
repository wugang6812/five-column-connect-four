"""Deterministically emit all 81 C4W5.Compact.SGZZero Lean 4 bank, shard, and main modules from sgz.py."""
import argparse
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sgz import control


def low_bits(h: int) -> int:
    return (1 << h) - 1


def col_key(b: int, h: int) -> int:
    return low_bits(h) + b


def word_to_bh(w: str):
    b = 0
    for r, ch in enumerate(w):
        if ch == "B":
            b |= 1 << r
    return b, len(w)


def encode_rec_key(s, q: int, d: int, tags: int) -> int:
    bs, hs = [], []
    for w in s:
        b, h = word_to_bh(w)
        bs.append(b)
        hs.append(h)
    h0h = hs[0] >> 1
    c1 = col_key(bs[1], hs[1])
    c2 = col_key(bs[2], hs[2])
    c3 = col_key(bs[3], hs[3])
    c4 = col_key(bs[4], hs[4])
    qbits = ((q >> 2) & 1) | (((q >> 3) & 1) << 1) | (((q >> 4) & 1) << 2)
    dbits = ((d >> 2) & 1) | (((d >> 4) & 1) << 1)
    tbits = (tags >> 1) & 15
    qdt = (qbits << 6) | (dbits << 4) | tbits
    return ((((((h0h << 4) | c1) << 17) | c2) << 17 | c3) << 17 | c4) << 9 | qdt


def append(s, i: int, ch: str):
    return s[:i] + (s[i] + ch,) + s[i + 1 :]


def lines(height: int):
    for x in (0, 1):
        for slope in (-1, 0, 1):
            for y in range(height):
                if 0 <= y + 3 * slope < height:
                    yield x, y, slope, tuple((x + j, y + j * slope) for j in range(4))


def build_and_emit(out_dir: Path, n: int, stretch: bool, mod_prefix: str, block_size: int = 32, blocks_per_shard: int = 64):
    t0 = time.time()
    width = 17
    capacity = (6, 3, n, n, n)
    base = (0, n - 3, 0, 0, 0)
    seam = (6, 0, 7, 8, 7) if stretch else (6, 0, n + 1, n + 1, n + 1)
    root = ("", "", "BWB", "W", "")

    def cell(i: int, y: int) -> int:
        return 1 << (width * i + y)

    allMask = (1 << 85) - 1
    floorMask = sum(cell(i, 0) for i in (0, 2, 3, 4))
    firstMask = sum(cell(i, seam[i]) for i in (2, 3, 4)) if stretch else 0
    nonFirstMask = allMask ^ firstMask
    band = tuple(sum(cell(i, y) for y in range(lo, lo + cap)) for i, (lo, cap) in enumerate(zip(base, capacity)))
    even = tuple(
        sum(cell(i, y) for y in range(base[i], base[i] + capacity[i]) if y % 2 == 0)
        for i in range(5)
    )
    odd = tuple(a ^ b for a, b in zip(band, even))

    def geometry(delta: int):
        Z = n + delta
        wall = "WB" * ((Z - 4) // 2) + "B"
        white, black = set(), {}
        for x0, y0, dy, line in lines(Z):
            m = 0
            may_w = may_b = True
            wall_exc = False
            for i, y in line:
                if i == 1 and y < len(wall):
                    may_w &= wall[y] == "W"
                    may_b &= wall[y] == "B"
                    wall_exc |= y == 0
                elif (i == 0 and y >= 6) or (stretch and i >= 2 and seam[i] <= y < seam[i] + delta):
                    may_b = False
                else:
                    r = y - delta if (i == 1 or (stretch and i >= 2 and y >= seam[i] + delta)) else y
                    m |= cell(i, r)
            if may_w and m:
                white.add((m, wall_exc))
            if may_b:
                black[m] = (x0, y0, dy)
        return white, black

    Ds = (0, 2, 4, 6, 8) if stretch else (0,)
    geoms = [geometry(D) for D in Ds]
    W_all = sorted(set.union(*(w for w, _ in geoms)))
    W0 = sorted([m for m, e0 in W_all if e0])
    W1 = sorted([m for m, e0 in W_all if not e0])

    TL_masks = sorted(set.intersection(*(set(b.keys()) for _, b in geoms)))
    TL = []
    for m in TL_masks:
        x0_0, y0_0, dy_0 = geoms[0][1][m]
        if not stretch:
            is_top = False
        else:
            x0_8, y0_8, dy_8 = geoms[-1][1][m]
            is_top = (x0_0, y0_0, dy_0) != (x0_8, y0_8, dy_8)
        TL.append((m, x0_0, y0_0, dy_0, is_top))

    BV = []
    for i in range(5):
        for r in range(base[i], base[i] + capacity[i] - 3):
            if not (stretch and i >= 2 and r < seam[i] <= r + 3):
                BV.append(15 * cell(i, r))
    BV.append(3 * cell(1, n - 3))
    BV = sorted(set(BV))
    B_all = [x[0] for x in TL] + BV

    def word_masks(i: int, word: str):
        w = b = 0
        lo = base[i]
        for r, c in enumerate(word):
            if c == "W":
                w |= cell(i, lo + r)
            else:
                b |= cell(i, lo + r)
        nxt = cell(i, lo + len(word)) if len(word) < capacity[i] else 0
        return w, b, nxt

    def masks(s):
        w = b = nxt = 0
        for i, word in enumerate(s):
            wi, bi, ni = word_masks(i, word)
            w |= wi
            b |= bi
            nxt |= ni
        return w, b, nxt

    def levels(s, tags: int):
        return tuple(base[i] + len(a) + ((tags >> i) & 1) for i, a in enumerate(s))

    def find_stop_tag(s, q: int, d: int, tags: int, fresh: bool) -> int:
        w, b, nxt = masks(s)
        for idx, m in enumerate(B_all):
            if (m & b) == m:
                return 1 + idx
        if any(len(a) < capacity[i] and len(a) != seam[i] and a.endswith("WWW") for i, a in enumerate(s)):
            return 0
        occ = w | b
        emp = allMask ^ occ
        exc = (w | nxt) & (floorMask | (w << 1)) & nonFirstMask
        holes = [m & emp for m in W0 if not (m & b)] + [m & emp for m in W1 if not (m & b) and (m & exc)]
        odds = [i for i, p in enumerate(levels(s, tags)) if (p + ((q >> i) & 1)) % 2]

        def covers(z: int) -> bool:
            return all(m & z for m in holes)

        for i in odds:
            if covers(even[i]):
                return 76 + i
        guard = sum(odd[i] for i in range(5) if i not in odds)
        for tl_idx, (m, _, _, _, _) in enumerate(TL):
            u = m & (allMask ^ b)
            if not u or (u & (u - 1)) or (u & w):
                continue
            t = (u.bit_length() - 1) // width
            if t in odds and (u & even[t]):
                above = band[t] & (allMask ^ (u - 1))
                if covers(guard | even[t] | above):
                    return 81 + tl_idx
        if stretch:
            for pivot9 in (False, True):
                if (pivot9 and not fresh) or (not pivot9 and not (b & cell(3, 7))):
                    continue
                for high in (2, 4):
                    pending = []
                    for i in (2, 4):
                        gap_possible = (i == high) or pivot9
                        v = cell(i, 8) if i == high else (0 if pivot9 else cell(i, 6))
                        if (v & w) or (gap_possible and ((d >> i) & 1)):
                            break
                        if (v & (allMask ^ b)) or (gap_possible and len(s[i]) <= 7):
                            pending.append(i)
                    else:
                        dt = (2 if pivot9 else 0) + (1 if high == 4 else 0)
                        if not pending:
                            return 116 + dt
                        if len(pending) == 1 and pending[0] in odds and covers(guard | even[pending[0]]):
                            return 116 + dt
        return 0

    visited = {}
    stack = [(root, 0, 0, 0)]
    seen = set()

    while stack:
        st = stack.pop()
        k = encode_rec_key(*st)
        if k in seen:
            continue
        seen.add(k)
        s, q, d, tags = st
        h = levels(s, tags)
        col_actions = [None] * 5

        for w_col, word in enumerate(s):
            cap = bool((tags >> w_col) & 1)
            if len(word) == capacity[w_col] and not cap:
                col_actions[w_col] = ("skip",)
                continue
            if (q >> w_col) & 1:
                u = (append(s, w_col, "B"), q ^ (1 << w_col), d, tags)
                tagA = find_stop_tag(*u, False)
                uk = encode_rec_key(*u)
                col_actions[w_col] = ("q", tagA, uk)
                if tagA == 0 and uk not in seen:
                    stack.append(u)
                continue

            if cap:
                r_s, rt = s, tags ^ (1 << w_col)
            else:
                r_s, rt = append(s, w_col, "W"), tags

            def try_j(j):
                if j == w_col and cap:
                    return None
                new_odd = bool((rt >> j) & 1)
                boundary = len(r_s[j]) == capacity[j]
                if boundary and not new_odd and (j == 0 or j != w_col):
                    return None
                must = (
                    j != w_col
                    and not cap
                    and (h[w_col] + 5 > n or (w_col >= 2 and len(r_s[w_col]) == seam[w_col]))
                )
                choices = []
                if boundary:
                    choices.append(((r_s, q, d, rt ^ (1 << j)), False))
                else:
                    if j >= 2 and len(r_s[j]) == seam[j]:
                        choices.append(
                            ((r_s, q ^ (1 << j), d | ((1 << j) if j != 3 else 0), rt), j == 3 and bool(q & 8))
                        )
                    if not ((q >> j) & 1):
                        choices.append(((append(r_s, j, "B"), q, d, rt), False))
                ans = []
                for u, fr in choices:
                    z = find_stop_tag(*u, fr)
                    if must and not (1 <= z <= len(B_all)):
                        return None
                    if z == 0 and j != w_col and (j == 0 or w_col == 0):
                        return None
                    ans.append((u, z))
                return ans

            chosen_j, chosen_ans = None, None
            for j in (3, 2, 4, 1, 0):
                a = try_j(j)
                if a is not None and all(z != 0 for _, z in a):
                    chosen_j, chosen_ans = j, a
                    break
            if chosen_j is None:
                chosen_j = control(n, s, h, q, d, w_col)
                chosen_ans = try_j(chosen_j)
                assert chosen_ans is not None

            outs = []
            for u, z in chosen_ans:
                uk = encode_rec_key(*u)
                outs.append((z, uk))
                if z == 0 and uk not in seen:
                    stack.append(u)
            col_actions[w_col] = ("step", chosen_j, outs)

        visited[k] = col_actions

    rows = sorted(visited.items())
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

    blocks = []
    for bi in range(num_blocks):
        chunk = rows[bi * block_size : (bi + 1) * block_size]
        bias = chunk[0][0]
        span = chunk[-1][0] - bias
        lr = max(2, span + 1)
        kp = 0
        hp = 0
        for idx, (k, col_actions) in enumerate(chunk):
            kp += (k - bias) * (lr ** idx)
            hw195 = 0
            for i in range(5):
                act = col_actions[i]
                if act[0] == "skip":
                    h39 = 0
                elif act[0] == "q":
                    tagA, uk = act[1], act[2]
                    outA = tagA if tagA else key_to_out[uk]
                    h39 = outA << 18
                else:
                    _, j, outs = act
                    tagA, ukA = outs[0]
                    outA = tagA if tagA else key_to_out[ukA]
                    if len(outs) == 2:
                        tagB, ukB = outs[1]
                        outB = tagB if tagB else key_to_out[ukB]
                    else:
                        outB = 0
                    h39 = (j << 36) | (outA << 18) | outB
                hw195 |= h39 << (39 * i)
            hp |= hw195 << (195 * idx)
        blocks.append((len(chunk), lr, bias, kp, hp, chunk[0][0]))

    def emit_wAt(fn_name, W_list):
        out = [f"def {fn_name} : Nat → Nat → List Nat"]
        for i in range(5):
            for h in range(capacity[i]):
                bit = 1 << (width * i + base[i] + h)
                ms = [m for m in W_list if m & bit]
                if ms:
                    out.append(f"  | {i}, {h} => [" + ", ".join(str(m) for m in ms) + "]")
        out.append("  | _, _ => []")
        return out

    lines_out = [
        "import C4W5.Compact.SGZZero.Check",
        f"namespace C4W5.Compact.SGZZero.{mod_prefix}",
        "open C4W5.Compact.SGZZero",
        "",
    ]
    lines_out.extend(emit_wAt("wAt0Fn", W0))
    lines_out.append("")
    lines_out.extend(emit_wAt("wAt1Fn", W1))
    lines_out.extend([
        "",
        "def cfg : Cfg where",
        f"  N := {n}",
        f"  stretch := {'true' if stretch else 'false'}",
        "  W0 := [" + ", ".join(str(m) for m in W0) + "]",
        "  W1 := [" + ", ".join(str(m) for m in W1) + "]",
        "  wAt0 := wAt0Fn",
        "  wAt1 := wAt1Fn",
        "  TL := [" + ", ".join(f"({m}, {x0}, {y0}, ({dy} : Int), {'true' if it else 'false'})" for m, x0, y0, dy, it in TL) + "]",
        "  B := [" + ", ".join(str(m) for m in B_all) + "]",
        f"  nTL := {len(TL)}",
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
        f"  cells0 := {band[0]}",
        f"  cells1 := {band[1]}",
        f"  cells2 := {band[2]}",
        f"  cells3 := {band[3]}",
        f"  cells4 := {band[4]}",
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
    root_k = encode_rec_key(root, 0, 0, 0)
    lines_out.append(f"def bank : KeyBank := {root_name}")
    lines_out.append(f"def rootKey : Nat := {root_k}")
    lines_out.append("theorem root_mem : Contains bank rootKey := mem_sound (by decide +kernel)")
    lines_out.append(f"end C4W5.Compact.SGZZero.{mod_prefix}")

    out_dir.mkdir(parents=True, exist_ok=True)
    bank_file = out_dir / f"{mod_prefix}Bank.lean"
    bank_file.write_bytes(("\n".join(lines_out) + "\n").encode("utf-8"))

    shard_mods = []
    for si in range(0, len(blocks), blocks_per_shard):
        s_idx = si // blocks_per_shard
        s_mod = f"{mod_prefix}S{s_idx:02d}"
        shard_mods.append(s_mod)
        slines = [
            f"import C4W5.Compact.SGZZero.{mod_prefix}Bank",
            f"namespace C4W5.Compact.SGZZero.{mod_prefix}",
            "open C4W5.Compact.SGZZero",
            "set_option maxHeartbeats 0",
        ]
        for bi in range(si, min(si + blocks_per_shard, len(blocks))):
            cnt, lr, bias, kp, hp, _ = blocks[bi]
            slines.append(
                f"theorem blk{bi}_ok : ∀ k, Contains blk{bi} k → RecOK cfg bank k :=\n"
                f"  checkBlock_sound (hintPayload := {hp}) (by decide +kernel)"
            )
        slines.append(f"end C4W5.Compact.SGZZero.{mod_prefix}")
        (out_dir / f"{s_mod}.lean").write_bytes(("\n".join(slines) + "\n").encode("utf-8"))

    mlines = [f"import C4W5.Compact.SGZZero.{sm}" for sm in shard_mods] + [
        f"namespace C4W5.Compact.SGZZero.{mod_prefix}",
        "open C4W5.Compact.SGZZero",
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
    mlines.append(f"end C4W5.Compact.SGZZero.{mod_prefix}")
    (out_dir / f"{mod_prefix}Main.lean").write_bytes(("\n".join(mlines) + "\n").encode("utf-8"))
    print(f"Emitted {mod_prefix}: {len(rows)} rows, {len(blocks)} blocks, {len(shard_mods)} shards ({time.time() - t0:.1f}s)")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    default_out = Path(__file__).resolve().parents[3] / "lean" / "C4W5" / "Compact" / "SGZZero"
    ap.add_argument("--out", type=Path, default=default_out)
    out = ap.parse_args().out
    build_and_emit(out, 14, False, "Z0", block_size=32, blocks_per_shard=40)
    build_and_emit(out, 16, True, "Z1", block_size=32, blocks_per_shard=64)


if __name__ == "__main__":
    main()
