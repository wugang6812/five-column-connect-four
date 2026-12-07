"""Five-column G(b). The five input words are bottom first, before White moves."""
from functools import lru_cache


def initial(b):
    return ("", "WB" * b + "B", "BWB", "W", "")


def advance(cols, i, colour):
    return cols[:i] + (cols[i] + colour,) + cols[i + 1:]


@lru_cache(maxsize=128)
def geometry(H):
    stride = H + 1
    col = tuple(((1 << H) - 1) << (i * stride) for i in range(5))
    board = sum(col)
    bottom = sum(1 << (i * stride) for i in range(5))
    even = tuple(c & (((1 << H) - 1) // 3 << (i * stride)) for i, c in enumerate(col))
    slopes = tuple((d, board & (board >> d) & (board >> (2*d)) & (board >> (3*d)))
                   for d in (stride - 1, stride, stride + 1))
    return board, bottom, col, even, slopes


@lru_cache(maxsize=8192)
def black_word(word):
    return int(word[::-1].replace("B", "1").replace("W", "0") or "0", 2)


def stones(H, cols):
    dark = pale = 0
    for i, word in enumerate(cols):
        bits = black_word(word)
        shift = i * (H + 1)
        dark |= bits << shift
        pale |= (((1 << len(word)) - 1) ^ bits) << shift
    return dark, pale


def four(H, bits):
    for d in (1, H, H+1, H+2):
        pair = bits & (bits >> d)
        if pair & (pair >> (2*d)):
            return True
    return False


def hits(bits, d):
    return bits | (bits >> d) | (bits >> (2*d)) | (bits >> (3*d))


def plan(H, height, black, white):
    """Claim or LongThreat. A witness consists of the odd column and the rule for a cap."""
    board, bottom, col, even, slopes = geometry(H)
    free = board & ~(black | white)
    landing = free & ((black | white) + bottom)
    if landing & (white << 1) & (white << 2) & (white << 3):
        return None
    exceptional = (white | landing) & (bottom | (white << 1))
    danger = [(d, starts & ~hits(black, d) & hits(exceptional, d)) for d, starts in slopes]

    def protects(mask):
        holes = mask & free
        return all(not (origins & ~hits(holes, d)) for d, origins in danger)

    guard = 0
    for i in range(5):
        if height[i] % 2:
            if protects(even[i]):
                return i, False
        else:
            guard |= col[i] ^ even[i]
    targets = 0
    for d, starts in slopes:
        a, b, c = black >> d, black >> (2*d), black >> (3*d)
        targets |= starts & a & b & c
        targets |= (starts & black & b & c) << d
        targets |= (starts & black & a & c) << (2*d)
        targets |= (starts & black & a & b) << (3*d)
    for i in range(5):
        ts = targets & free & even[i]
        if height[i] % 2 and ts and protects(guard | even[i] | (col[i] & -(ts & -ts))):
            return i, True
    return None


CUT = (6, 0, 7, 8, 7)


def project(b, H, cols):
    Z = 2*b + 4
    n = min(16, Z)
    gap = Z - n
    words, levels = [], []
    q = d = 0
    for i, col in enumerate(cols):
        h = len(col)
        if i == 0:
            word = col[:CUT[0]]
            level = len(word)
        elif i == 1:
            word = col[Z-3:Z]
            level = min(h, Z) - gap
        else:
            k = CUT[i]
            omitted = col[k:k+gap]
            word = col[:min(k, Z)] + col[k+gap:Z]
            level = len(word)
            q |= (len(omitted) % 2) << i
            if i != 3 and "B" in omitted[::2]:
                d |= 1 << i
        if i and h >= Z:
            level = n + (h % 2)
        words.append(word)
        levels.append(level)
    return n, tuple(words), tuple(levels), q, d


# PROGRAM_START
PROGRAM = (
    (67, 0, 4, 5),
    (99, 0, 5, 6),
    (28, 0, 2, 5),
    (62, 0, 5, 8),
    (9, 12, 5, 2),
    (28, 0, 2, 10),
    (76, 0, 9, 11),
    (10, 11, 12, 5),
    (64, 0, 2, 5),
    (67, 0, 14, 2),
    (55, 0, 2, 15),
    (7, 13, 5, 16),
    (15, 0, 17, 5),
    (99, 0, 18, 5),
    (11, 6, 13, 19),
    (9, 6, 5, 2),
    (64, 0, 5, 21),
    (65, 0, 2, 5),
    (10, 10, 2, 23),
    (30, 0, 2, 24),
    (103, 0, 22, 25),
    (81, 0, 20, 26),
    (10, 8, 7, 27),
    (68, 0, 28, 5),
    (7, 13, 5, 1),
    (98, 0, 5, 30),
    (0, 1, 29, 31),
    (10, 12, 2, 5),
    (99, 0, 33, 5),
    (5, 10, 34, 5),
    (5, 4, 5, 2),
    (56, 0, 35, 36),
    (95, 0, 5, 37),
    (9, 9, 36, 2),
    (9, 8, 5, 39),
    (64, 0, 38, 40),
    (11, 6, 5, 41),
    (106, 0, 4, 1),
    (96, 0, 43, 5),
    (105, 0, 44, 2),
    (80, 0, 42, 45),
    (77, 0, 5, 46),
    (0, 2, 32, 47),
    (84, 0, 4, 5),
    (82, 0, 5, 49),
    (99, 0, 50, 4),
    (9, 8, 4, 1),
    (1, 15, 52, 1),
    (81, 0, 5, 4),
    (80, 0, 53, 54),
    (0, 2, 5, 55),
    (11, 9, 51, 56),
    (16, 0, 5, 4),
    (94, 0, 4, 5),
    (81, 0, 4, 59),
    (26, 0, 5, 1),
    (96, 0, 61, 5),
    (9, 14, 60, 62),
    (80, 0, 4, 63),
    (0, 2, 58, 64),
    (11, 10, 57, 65),
    (4, 4, 1, 4),
    (71, 0, 67, 2),
    (10, 16, 5, 68),
    (6, 1, 5, 69),
    (6, 7, 4, 1),
    (4, 8, 1, 71),
    (11, 11, 72, 4),
    (11, 9, 2, 73),
    (9, 6, 2, 74),
    (6, 3, 70, 75),
    (0, 2, 5, 76),
    (55, 0, 4, 5),
    (78, 0, 4, 78),
    (76, 0, 79, 5),
    (7, 15, 80, 4),
    (95, 0, 81, 5),
    (98, 0, 82, 4),
    (11, 11, 5, 4),
    (54, 0, 84, 4),
    (2, 3, 83, 85),
    (26, 0, 86, 4),
    (11, 13, 87, 5),
    (10, 15, 88, 4),
    (97, 0, 89, 5),
    (6, 9, 90, 4),
    (15, 0, 91, 5),
    (7, 13, 5, 4),
    (6, 7, 4, 5),
    (76, 0, 94, 5),
    (10, 13, 5, 95),
    (11, 9, 93, 96),
    (26, 0, 97, 4),
    (6, 3, 5, 4),
    (3, 16, 99, 4),
    (7, 15, 98, 100),
    (10, 11, 5, 101),
    (98, 0, 5, 4),
    (2, 3, 103, 5),
    (5, 3, 4, 104),
    (71, 0, 5, 105),
    (3, 16, 106, 5),
    (72, 0, 102, 107),
    (16, 0, 108, 5),
    (9, 3, 109, 5),
    (7, 13, 5, 2),
    (78, 0, 5, 111),
    (62, 0, 112, 2),
    (64, 0, 2, 113),
    (9, 9, 110, 114),
    (26, 0, 5, 4),
    (79, 0, 116, 5),
    (4, 12, 117, 5),
    (11, 10, 5, 118),
    (11, 8, 4, 5),
    (8, 4, 119, 120),
    (6, 6, 5, 121),
    (5, 7, 5, 4),
    (9, 12, 123, 4),
    (6, 5, 124, 5),
    (81, 0, 5, 125),
    (10, 8, 5, 126),
    (9, 10, 122, 127),
    (14, 0, 115, 128),
    (13, 0, 92, 129),
    (10, 11, 5, 4),
    (6, 2, 5, 131),
    (11, 12, 5, 132),
    (7, 17, 133, 58),
    (9, 9, 5, 2),
    (77, 0, 5, 135),
    (64, 0, 5, 136),
    (10, 12, 134, 137),
    (0, 2, 130, 138),
    (5, 1, 77, 139),
    (10, 2, 66, 140),
    (11, 7, 48, 141),
    (11, 6, 5, 2),
    (68, 0, 5, 143),
    (99, 0, 5, 144),
    (63, 0, 2, 5),
    (2, 1, 2, 146),
    (10, 12, 147, 5),
    (11, 4, 2, 5),
    (65, 0, 149, 5),
    (5, 7, 150, 2),
    (30, 0, 2, 151),
    (10, 8, 5, 152),
    (5, 6, 148, 153),
    (9, 8, 5, 154),
    (15, 0, 145, 155),
    (83, 0, 5, 2),
    (96, 0, 2, 5),
    (14, 0, 158, 5),
    (64, 0, 159, 2),
    (80, 0, 157, 160),
    (54, 0, 3, 2),
    (70, 0, 162, 5),
    (7, 13, 163, 5),
    (80, 0, 3, 164),
    (64, 0, 2, 3),
    (95, 0, 166, 3),
    (4, 6, 2, 167),
    (67, 0, 168, 2),
    (3, 15, 169, 2),
    (7, 13, 162, 170),
    (79, 0, 171, 5),
    (30, 0, 1, 3),
    (71, 0, 5, 173),
    (6, 9, 174, 5),
    (73, 0, 175, 1),
    (7, 13, 3, 2),
    (78, 0, 3, 177),
    (63, 0, 2, 178),
    (64, 0, 2, 179),
    (9, 9, 3, 180),
    (9, 6, 176, 181),
    (13, 0, 172, 182),
    (10, 11, 165, 183),
    (10, 3, 161, 184),
    (5, 8, 3, 2),
    (5, 6, 3, 2),
    (5, 8, 187, 3),
    (7, 13, 188, 3),
    (9, 6, 186, 189),
    (78, 0, 5, 3),
    (80, 0, 190, 191),
    (15, 0, 185, 192),
    (11, 7, 156, 193),
    (10, 7, 3, 5),
    (10, 3, 2, 195),
    (81, 0, 5, 196),
    (96, 0, 5, 197),
    (82, 0, 5, 198),
    (71, 0, 5, 3),
    (2, 3, 200, 5),
    (55, 0, 5, 201),
    (73, 0, 202, 3),
    (15, 0, 5, 203),
    (5, 4, 5, 204),
    (9, 12, 5, 3),
    (4, 16, 3, 5),
    (9, 2, 207, 5),
    (13, 0, 208, 3),
    (96, 0, 206, 209),
    (2, 1, 3, 5),
    (7, 15, 5, 3),
    (76, 0, 3, 212),
    (10, 12, 211, 213),
    (11, 13, 210, 214),
    (11, 15, 215, 5),
    (72, 0, 216, 5),
    (72, 0, 3, 5),
    (63, 0, 1, 5),
    (6, 5, 219, 3),
    (11, 13, 220, 1),
    (9, 10, 218, 221),
    (6, 3, 5, 222),
    (80, 0, 223, 5),
    (5, 5, 217, 224),
    (77, 0, 205, 225),
    (10, 8, 199, 226),
    (55, 0, 3, 5),
    (14, 0, 2, 3),
    (9, 7, 228, 229),
    (9, 6, 5, 230),
    (5, 9, 5, 2),
    (6, 4, 3, 232),
    (15, 0, 233, 5),
    (11, 12, 231, 234),
    (10, 14, 5, 3),
    (11, 14, 5, 236),
    (83, 0, 3, 1),
    (67, 0, 238, 5),
    (95, 0, 1, 3),
    (10, 15, 3, 240),
    (26, 0, 241, 1),
    (10, 13, 1, 242),
    (1, 15, 239, 243),
    (9, 10, 244, 1),
    (11, 10, 5, 245),
    (95, 0, 3, 5),
    (5, 10, 247, 5),
    (11, 12, 246, 248),
    (9, 6, 237, 249),
    (13, 0, 235, 250),
    (16, 0, 227, 251),
    (11, 8, 194, 252),
    (0, 3, 142, 253),
)
# PROGRAM_END


def default(n, h, w):
    if h[w] != n+1:
        return w
    return next((j for j in (3, 2, 4, 1, 0)
                 if j != w and (h[j] < (6 if j == 0 else n) or h[j] == n+1)), 0)


def control(n, words, h, q, d, w):
    if (w == 0 or (h[w] != n+1 and
            (w <= 2 or (w == 3 and h[w] >= 7) or (w == 4 and h[w] >= 11)))):
        return w
    f = [w, n, *h, *(n+2-x for x in h), *((x+(q>>i & 1)) % 2 for i,x in enumerate(h)),
         *(q>>i & 1 for i in range(5)), *(d>>i & 1 for i in range(5))]
    pc = len(PROGRAM) + 5
    while pc >= 6:
        feature, bound, yes, no = PROGRAM[pc-6]
        if feature < 27:
            value = f[feature]
        else:
            i, row = divmod(feature-27, 16)
            if i == 1:
                row -= n-3
            value = row >= 0 and words[i][row:row+1] == "B"
        pc = yes if value <= bound else no
    return default(n, h, w) if pc == 5 else pc


def black_reply(b, H, cols, white_col):
    """Return the Black column, or None exactly when White filled the real board.

    The domain consists of reachable, nonterminal White turns from initial(b).
    """
    cols = tuple("".join(col) for col in cols)
    w = white_col
    Z = 2*b + 4
    if b < 5 or H % 2 or H < Z+2 or len(cols) != 5 or not 0 <= w < 5:
        raise ValueError("expected a wide G(b) board and a column in 0..4")
    h = tuple(map(len, cols))
    if max(h) > H or h[w] >= H:
        raise ValueError("illegal White move")
    v = list(h)
    v[w] += 1
    legal = [i for i in range(5) if v[i] < H]
    if not legal:
        return None
    black, white = stones(H, cols)
    pale = white | (1 << (w*(H+1)+h[w]))
    moves = [(j, black | (1 << (j*(H+1)+v[j]))) for j in legal]
    for j, dark in moves:
        if four(H, dark):
            return j
    capped = v[w] == H
    if min(h) > Z:
        return legal[0] if capped else w
    witness = plan(H, h, black, white)
    if witness is not None:
        if not capped:
            return w
        t, long = witness
        return next(j for j in legal if j != t and (not long or v[j] % 2))
    gap = Z - min(Z, 16)
    if ((w == 0 and h[w] >= CUT[0]) or (w >= 2 and CUT[w] <= h[w] < CUT[w]+gap)
            or (h[w] >= Z and not capped)):
        return w
    for j, dark in moves:
        if j != w and not capped and h[w]+5 > Z:
            continue
        v[j] += 1
        witness = plan(H, v, dark, pale)
        v[j] -= 1
        if witness is not None:
            return j
    return control(*project(b, H, cols), w)
