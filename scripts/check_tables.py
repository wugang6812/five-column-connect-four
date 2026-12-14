"""Independently check the edge-opening strategies and archived v1.2.0-v1.3.4 SG5Zero/SGZZero reference tables without invoking Lean."""
import argparse
import subprocess
import sys
from pathlib import Path

from artifacts import ROOT


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--assets", type=Path, help="optional unused compatibility flag (no external table archives needed)")
    ap.parse_args()
    checks = ROOT / "tools" / "tables"
    commands = [
        ("Archived v1.2.0-v1.3.4 SG5Zero reference (superseded by LongWallZero in v1.4.0)", [checks / "sg5zero" / "check.py"]),
        ("Archived v1.2.0-v1.3.4 SGZZero reference (superseded by LongWallZero in v1.4.0)", [checks / "sgzzero" / "check.py"]),
        ("Edge-opening strategies & centre obstructions (v1.3.0)", [ROOT / "tools" / "edge" / "check.py"]),
    ]
    for label, cmd in commands:
        print(f"=== Checking {label} ===", flush=True)
        subprocess.run([sys.executable, "-X", "utf8", *cmd], cwd=cmd[0].parent, check=True)


if __name__ == "__main__":
    main()
