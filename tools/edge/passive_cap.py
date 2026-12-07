"""Exact all-height value at a capped centre when White always covers.

Only six nonvertical windows and at most three possible last columns of
each Black line are tested. The number of integer operations is independent
of the height. Inputs are counts of initial WB pairs in the four side columns.
"""
from itertools import product


def least_line(height, initial, tops, start, slope, black):
    """Least central row of a monochrome line in this oriented window."""
    center_parity = 0 if black else 1
    old_parity = 1 - center_parity
    lower, upper = 0, height - 1
    for c in range(start, start + 4):
        if c == 2:
            continue
        offset = (c - 2) * slope
        lower = max(lower, -offset)
        upper = min(upper, tops[c] - 1 - offset)
        if (center_parity + offset) % 2 == old_parity:
            upper = min(upper, initial[c] - 1 - offset)
        else:
            lower = max(lower, initial[c] - offset)
    first = lower + ((center_parity - lower) % 2)
    return first if first <= upper else None


def cover_value(m, counts, with_witness=False):
    """Black chooses freely, White responds in the same column. B, D or W."""
    if m < 1 or len(counts) != 4 or any(n < 0 or n > m for n in counts):
        raise ValueError("expected four pair counts between 0 and m")
    a,b,c,d = counts
    h = 2*m
    initial = (2*a, 2*b, h, 2*c, 2*d)
    full = (h,)*5
    windows = tuple(product((0,1), (-1,0,1)))

    def white_line(tops):
        return any(least_line(h, initial, tops, x, s, False) is not None
                   for x,s in windows)

    for x,s in windows:
        y = least_line(h, initial, full, x, s, True)
        if y is None:
            continue
        new = {j:y+(j-2)*s for j in range(x,x+4)
               if j != 2 and y+(j-2)*s >= initial[j]}
        assert new
        for last in new:
            tops = list(initial)
            for j,row in new.items():
                tops[j] = row + (1 if j == last else 2)
            if not white_line(tops):
                witness = (x,s,y,last,tuple(tops))
                return ("B",witness) if with_witness else "B"
    value = "W" if white_line(full) else "D"
    return (value,None) if with_witness else value


def edge_status(m, edge, near, far):
    """Classify all lines through this edge while White replies in-column."""
    trap = near >= 2 and ((edge == 0 and far == 1) or
                         (edge == 1 and 1 <= far <= 2))
    down = max(2, edge)
    win = edge < m and not trap and (
        (near < m and far < m) or
        (edge < near and edge + 1 < far) or
        (down < m and down <= near and down <= far + 1))
    return trap, win


def edge_value(m, counts):
    a,b,c,d = counts
    left = edge_status(m,a,b,c)
    right = edge_status(m,d,c,b)
    return "B" if left[1] or right[1] else "W" if left[0] or right[0] else "D"


def passive_patterns(m, counts):
    """One orientation of the four passive families, for m >= 3."""
    a,b,c,d = counts
    return ((a == 0 and c == 1 and (d == m and b >= 2 or b == m and d >= 1)) or
            (a == 1 and c == 1 and min(b,d) >= 2 and max(b,d) == m) or
            (a == 1 and c == 2 and ((b,d) == (2,1) or
                                    d == m and b >= 2 or b == m and d >= 3)) or
            (a,b,c,d) == (1,1,m,1))


def cross_columns(m, counts):
    """Two tall columns to cross on their first new layer, if applicable."""
    for t, pair in ((counts,(1,4)),(counts[::-1],(3,0))):
        a,b,c,d=t
        if b == d < m and ((a in (0,1) and c == 1 and b >= 2) or
                            (a == 1 and c == 2 and b >= 3)):
            return pair
    return None


def white_reply(m, counts, board, black_column):
    """Reply after Black's indicated move from a certified cap position.

    board contains the five bottom-first strings immediately BEFORE that move.
    Call only on continuing play, stopping when either color makes four.
    """
    pair = cross_columns(m,counts)
    if pair is None:
        if edge_value(m,counts) != "W":
            raise ValueError("not one of the certified White-winning roots")
        return black_column
    if black_column in pair:
        q,r=pair
        initial=2*counts[1 if pair==(1,4) else 2]
        if len(board[q]) == initial == len(board[r]) or len(board[black_column])+1 == 2*m:
            return r if black_column==q else q
    return black_column


def audit():
    from collections import Counter
    from cover_probe import covered_value,load_results
    for m in range(1,9):
        totals=Counter();actual=load_results("a",2*m)
        for t in product(range(m+1),repeat=4):
            value=cover_value(m,t)
            assert value==covered_value(2*m,t),(m,t,value)
            assert value==edge_value(m,t),(m,t,value)
            if m>=3:
                assert (value=="W") == (passive_patterns(m,t) or passive_patterns(m,t[::-1]))
                assert not (value=="W" and cross_columns(m,t))
                key=",".join(map(str,min(t,t[::-1])))
                assert (value=="W" or bool(cross_columns(m,t)))==(actual[key]=="W")
            totals[value]+=1
        if m>=3:
            assert totals["W"]==12*m-15
            assert sum(bool(cross_columns(m,t)) for t in product(range(m+1),repeat=4))==6*m-14
        print(f"PASS H={2*m} agreement_with_full_cover_game={sum(totals.values())}"
              f" black={totals['B']} draw={totals['D']} white={totals['W']}",flush=True)
    for m in (9,25,1000,10**30,10**100):
        assert cover_value(m,(1,2,2,1))=="W"
        assert cover_value(m,(m,m,m,m))=="D"
    print("PASS integer boundary counts through 10^100")


if __name__ == "__main__":
    audit()
