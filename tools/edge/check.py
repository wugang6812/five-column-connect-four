"""Independent stdlib verification of the v1.3.0 edge-opening strategies and obstruction formulas."""
from itertools import product
import time

import passive_cap
import strategy


def segments(h: int):
    for x, y in product(range(5), range(h)):
        for dx, dy in ((0, 1), (1, 0), (1, 1), (1, -1)):
            pts = tuple((x + j * dx, y + j * dy) for j in range(4))
            if all(0 <= i < 5 and 0 <= r < h for i, r in pts):
                yield pts


def exhaust(h: int, mode: str) -> tuple[int, int]:
    if mode == "edge":
        g = strategy.EdgeStrategy(h)
        op, init = g.opening(), 0
    elif mode == "five":
        g = strategy.FiveStrategy(h)
        op, init = g.opening(), g.initial_state
    elif mode == "bounded":
        g = strategy.BoundedStrategy(h, "switches")
        op, init = g.opening(), g.initial_credit
    else:
        raise ValueError(mode)

    root = [""] * 5
    root[op] = "B"
    geoms = tuple(segments(h))
    by_cell = {(c, y): [s for s in geoms if (c, y) in s] for c, y in product(range(5), range(h))}

    def won(b, c, p):
        return any(all(y < len(b[x]) and b[x][y] == p for x, y in s) for s in by_cell[c, len(b[c]) - 1])

    seen = set()
    edges = 0

    def visit(cols, state):
        nonlocal edges
        if (cols, state) in seen:
            return
        seen.add((cols, state))
        for w, col in enumerate(cols):
            if len(col) == h:
                continue
            edges += 1
            after = list(cols)
            after[w] += "W"
            assert not won(after, w, "W"), f"White won at H={h} mode={mode}"
            sizes = tuple(map(len, cols))
            view = [c[: g.slice.h] for c in cols]
            if mode in ("five", "bounded"):
                c, nxt = g.reply(sizes, view, w, state)
            else:
                c, nxt = g.reply(sizes, view, w), 0
            if c is None:
                assert all(len(col2) == h for col2 in after)
                continue
            rem = nxt.remaining if mode == "five" else nxt
            assert len(after[c]) < h and rem >= 0
            after[c] += "B"
            if mode == "five":
                paid = int(len(cols[w]) + 1 < h and c != w and not won(after, c, "B"))
                assert state.remaining - nxt.remaining == paid
                assert 0 <= nxt.remaining <= 5
            if not won(after, c, "B") and any(len(x) < h for x in after):
                visit(tuple(after), nxt)

    visit(tuple(root), init)
    return len(seen), edges


def main() -> None:
    t0 = time.perf_counter()
    for h in (2, 4, 6):
        n, e = exhaust(h, "edge")
        print(f"PASS EdgeStrategy H={h}: white_nodes={n} legal_white_edges={e} white_wins=0", flush=True)
        n5, e5 = exhaust(h, "five")
        print(f"PASS FiveStrategy H={h}: white_nodes={n5} legal_white_edges={e5} budget<=5 white_wins=0", flush=True)
    for h in (2, 4):
        nb, eb = exhaust(h, "bounded")
        print(f"PASS BoundedStrategy H={h}: white_nodes={nb} legal_white_edges={eb} white_wins=0", flush=True)

    # Projected high-height smoke test (H = 10^100, bottom-10-row-only interface)
    for use_long in (False, True):
        target = 10**100
        g = strategy.ProjectedStrategy(target, long_threats=use_long)
        sizes = [1, 0, 0, 0, 0]
        view = ["B", "", "", "", ""]
        for j in range(52):
            e = g.reply(sizes, view, 0)
            if sizes[0] < 10:
                view[0] += "W"
            sizes[0] += 1
            if sizes[e] < 10:
                view[e] += "B"
            sizes[e] += 1
            if j >= 12:
                assert e == 0
        sizes[0] = target - 2 + (sizes[0] % 2)
        resp = g.reply(sizes, view, 0)
        assert 0 <= resp < 5 and sizes[resp] + int(resp == 0) < target
        print(f"PASS ProjectedStrategy H=10^100 long={use_long} near_cap_reply={resp}", flush=True)

    # Exact centre-obstruction counts 12m-15 (passive) + 6m-14 (cross) = 18m-29 for m=3..8
    for m in range(3, 9):
        passive_w = 0
        cross_w = 0
        for counts in product(range(m + 1), repeat=4):
            ev = passive_cap.edge_value(m, counts)
            cv = passive_cap.cover_value(m, counts)
            assert ev == cv, (m, counts, ev, cv)
            pat = passive_cap.passive_patterns(m, counts) or passive_cap.passive_patterns(m, counts[::-1])
            assert (ev == "W") == pat, (m, counts)
            if ev == "W":
                passive_w += 1
            elif passive_cap.cross_columns(m, counts) is not None:
                cross_w += 1
        assert passive_w == 12 * m - 15, (m, passive_w)
        assert cross_w == 6 * m - 14, (m, cross_w)
        assert passive_w + cross_w == 18 * m - 29
    print(f"PASS Center obstructions 12m-15 + 6m-14 = 18m-29 verified for m=3..8 ({time.perf_counter() - t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
