"""Exact outcome against White's fixed same-column reply after a central cap."""
from functools import lru_cache
from itertools import product
from pathlib import Path


@lru_cache(None)
def lines(height):
    return tuple(tuple((x + j*dx, y + j*dy) for j in range(4))
                 for x in range(5) for y in range(height)
                 for dx, dy in ((0,1),(1,0),(1,1),(1,-1))
                 if 0 <= x+3*dx < 5 and 0 <= y+3*dy < height)


def fill(height, counts):
    floors = tuple(2*i for i in (*counts[:2], height//2, *counts[2:]))
    black, white = [], []
    for line in lines(height):
        colors = [((r % 2 == 0) == (i == 2 or r >= floors[i])) for i,r in line]
        if all(colors):
            black.append(line)
        if not any(colors):
            white.append(line)
    return floors, black, white


def covered_value(height, counts):
    floors, black, white = fill(height, counts)
    for line in black:
        target = list(floors)
        last = []
        for i,r in line:
            if r >= floors[i]:
                target[i] = max(target[i],r+2)
        for i,r in line:
            if r >= floors[i] and target[i] == r+2:
                last.append(i)
        assert last
        for i in last:
            target[i] -= 1  # the last Black stone has landed; its cover has not
            if not any(all(y < target[c] for c,y in w) for w in white):
                return "B"
            target[i] += 1
    return "W" if white else "D"


def load_results(prefix, h):
    result = {}
    for path in sorted(Path(".").glob(f"{prefix}{h}*.tsv")):
        for row in path.read_text().splitlines():
            _, height, key, value, _ = row.split()
            assert int(height) == h
            if value == "?":
                continue
            if key in result:
                assert result[key] == value
            result[key] = value
    return result


if __name__ == "__main__":
    from collections import Counter
    for h in range(2,13,2):
        counts = Counter()
        real = load_results("a",h)
        for t in product(range(h//2+1),repeat=4):
            key = ",".join(map(str,min(t,t[::-1])))
            cover = covered_value(h,t)
            outcome = real.get(key,"?")
            counts[outcome,cover] += 1
            assert outcome=="?" or "WDB".index(outcome) <= "WDB".index(cover)
        print(h,sorted(counts.items()),flush=True)
