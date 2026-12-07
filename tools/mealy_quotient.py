"""Minimal output-preserving quotient for each fixed policy, after geometric exits.

A White column is an input. The five output columns, an illegal input, a full
board, a low Black win and the mandatory boundary pair are distinguished.
The physical board supplies the winning column and the analytic endgame rule.
"""
import base64
import gzip
import lzma
from pathlib import Path
import struct
import sys

from verify_bank import read_bank


GROUPS = ("h2", "h4", "h6", "h8", "h10", "z10")
PAID = ("switches/h2c0", "switches/h4c2", "switches/h6c0",
        "switches/h8c0", "joint17/h10c0", "joint21/z10c0")


def edges(key, replies, k, zone):
    bits = k + 1 + zone
    fields = [(key >> (bits * c)) % (1 << bits) for c in range(5)]
    levels = [f.bit_length() - 1 if f < 2 << k else k + (f >> k) - 1 for f in fields]
    ceiling = k + 2 * zone
    for w, level in enumerate(levels):
        action = (replies >> (3 * w)) & 7
        if action == 5:
            assert level == ceiling or sum(levels) + 1 == 5 * ceiling
            yield (5 if level == ceiling else 8), None
        elif action == 7:
            yield 7, None
        elif action == 6:
            assert zone and level == k
            yield 6, key + ((2 << k) << (w * bits))
        else:
            assert 0 <= action < 5
            white = 2 << level if level < k else 1 << k
            after = key + (white << (w * bits))
            h = levels[action] + int(action == w)
            assert h < ceiling
            yield action, after + ((1 << min(h, k)) << (action * bits))


def canonical(signatures, roots):
    layers = {}
    depths = [0]
    for node, signature in enumerate(signatures[1:], 1):
        assert all(token // 16 < node for token in signature)
        depth = 1 + max(depths[token // 16] for token in signature)
        depths.append(depth)
        layers.setdefault(depth, []).append(node)
    rename = {0: 0}
    ordered = [None]
    previous = (-1, 0)
    for group in layers.values():
        entries = []
        for node in group:
            signature = tuple(16 * rename[t // 16] + t % 16 for t in signatures[node])
            assert max(signature) < 1 << 21
            key = max(signature) // 16, sum(t << (21 * w) for w, t in enumerate(signature))
            entries.append((key, signature, node))
        for key, signature, node in sorted(entries):
            assert previous < key
            previous = key
            rename[node] = len(ordered)
            ordered.append(signature)
    for node, sig in enumerate(signatures[1:], 1):
        assert ordered[rename[node]] == tuple(16 * rename[t // 16] + t % 16 for t in sig)
    return ordered, [rename[root] for root in roots], rename


def minimize(policy, return_maps=False):
    families = ["quick/" + g for g in GROUPS] if policy == "compact" else ["bounded/" + p for p in PAID]
    numbers = {}
    signatures = [None]
    roots = []
    group_maps = []
    source_rows = 0
    for name in families:
        k, z, op, raw_keys, raw_replies = read_bank(name)
        rows = dict(zip(map(int, raw_keys), map(int, raw_replies)))
        root = sum((2 if c == op else 1) << ((k + 1 + z) * c) for c in range(5))
        assert root in rows
        classes = {}
        for key, replies in reversed(rows.items()):
            signature = []
            for action, child in edges(key, replies, k, z):
                if child is not None:
                    assert child > key
                dest = classes[child] if child in rows else 0
                signature.append(action + 16 * dest)
            sig = tuple(signature)
            if sig not in numbers:
                numbers[sig] = len(signatures)
                signatures.append(sig)
            classes[key] = numbers[sig]

        # A separate traversal starts at the actual opening and replays every
        # observable event in the minimized transducer against the source.
        covered = set()
        stack = [root]
        while stack:
            key = stack.pop()
            if key in covered:
                continue
            covered.add(key)
            sig = signatures[classes[key]]
            for packed, (action, child) in zip(sig, edges(key, rows[key], k, z), strict=True):
                assert packed % 16 == action and packed // 16 == classes.get(child, 0)
                if child in rows:
                    stack.append(child)
        assert covered == rows.keys(), (name, len(rows) - len(covered))
        roots.append(classes[root])
        if return_maps:
            group_maps.append(classes)
        source_rows += len(rows)
        print(f"{policy} {name} reachable_rows={len(rows)} classes_within_group={len(set(classes.values()))}")
    assert len(set(signatures)) == len(signatures)
    signatures, roots, rename = canonical(signatures, roots)
    words = [x for sig in signatures[1:] for x in sig]
    for node, sig in enumerate(signatures[1:], 1):
        assert all(x // 16 < node for x in sig)
    data = b"C4MEALY2" + struct.pack("<6I", *roots) + struct.pack(f"<{len(words)}I", *words)
    compressed = gzip.compress(data, compresslevel=9, mtime=0)
    path = Path("certs", "mealy_" + policy + ".gz")
    old = gzip.decompress(path.read_bytes()) if path.exists() else None
    if old is None or (old[:8] == b"C4MEALY1" and "--install" in sys.argv):
        path.write_bytes(compressed)
    else:
        assert old == data
    print(f"PASS {policy} source_rows={source_rows} minimal_nonterminal_classes={len(signatures)-1} "
          f"full_five_input_signatures={len(words)} gzip_bytes={len(path.read_bytes())} roots={roots}")
    if return_maps:
        return data, [{key: rename[state] for key,state in group.items()} for group in group_maps]
    return data


def install(data):
    marker = "# Generated by mealy_quotient.py from the five-switch relation."
    following = "# Generated by train.py from exhaustive residual decisions."
    target = Path("strategy.py")
    before, after = target.read_text(encoding="utf-8").split(following, 1)
    before = before.split(marker, 1)[0].rstrip()
    packed = lzma.compress(data, preset=6)
    blob = base64.b85encode(packed).decode("ascii")
    lines = [marker, "_five_machine_data = ("]
    lines += ["    " + repr(blob[i:i+96]) for i in range(0, len(blob), 96)]
    lines.append(")")
    target.write_text(before + "\n\n" + "\n".join(lines) + "\n\n" + following + after, encoding="utf-8")
    print(f"installed_five_switch_machine xz_bytes={len(packed)}")


if __name__ == "__main__":
    minimize("compact")
    data = minimize("five")
    if "--install" in sys.argv:
        install(data)
    from strategy import _five_machine
    assert _five_machine()[1] == data
    print("PASS embedded five-switch machine equals the independently reconstructed reachable quotient")
