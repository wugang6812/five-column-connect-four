"""Validate the project declaration closure reported by Lean's kernel environment."""
from pathlib import Path
import argparse


def audit(path):
    rows = [line.split("\t") for line in path.read_text(encoding="utf-8").splitlines()]
    assert rows and all(len(pair) == 2 for pair in rows)
    modules = {module for module, name in rows}
    names = {name for module, name in rows}
    assert "C4W5.zone_step2" in names and "C4W5.claimHyp_safe" in names
    assert "Grand.Exits.edge" in names and "C4W5.LongThreat.hyp_safe" in names
    assert not any("stretch" in name.lower() for name in names)
    forbidden = ("EvenClaim", "SG3LongPacked", "C4W5.Compact.SG5Zero", "C4W5.Compact.SGZZero",
                 "C4W5.Compact.STopZero", "C4W5.Compact.LongWallZero", "C4W5.Cert.Gen.")
    readers = {"C4W5.CompactZone.PackedBank", "C4W5.CompactZone.ClaimBank"}
    for module, name in rows:
        assert not module.startswith(forbidden), (module, name)
        if module.startswith("C4W5.CompactZone."):
            assert module in readers, (module, name)
        if module == "C4W5.Theory.ClaimStretch":
            assert name in {"C4W5.ClaimHyp", "C4W5.claimHyp_safe"} or name.startswith("C4W5.ClaimHyp."), name
        elif "stretch" in module.lower():
            assert module == "C4W5.Theory.Stretch", (module, name)
            assert name == "C4W5.stone_some_of_lt" or name == "C4W5.stone_take" or name.startswith("C4W5.stone_take."), name
    if path.name.startswith("theorem_"):
        assert "Grand.Quick.black_nonloss_five_columns" in names and "Grand.Exits.real" in names
    print(f"PASS {path.name} project_modules={len(modules)} referenced_declarations={len(rows)} "
          "stretch_lemmas=0 historical_concrete_certificates=0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--geometry-only", action="store_true")
    args = parser.parse_args()
    audit(Path("geometry_dependencies.tsv"))
    if not args.geometry_only:
        audit(Path("theorem_dependencies.tsv"))
