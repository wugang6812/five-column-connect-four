# Table production sources

These are the historical generator and checker sources shipped with the two remaining optimized table archives (`SG5` and `SGZ5R`). In `v1.1.0`, the former 172-shard `STop` table (along with `H10_Top` and `H12_Top`) was replaced by the zero-shard analytic proof `C4W5.Compact.STopZero`; the `v1.0.0` release retains the historical `STop` archives and readback inputs for citation.

For example, in the extracted `SG5` archive, Python 3.11+ can run `python3 cap_bank_source/verify_bundle.py` to check the packed representation against its supplied inputs. For `SGZ5R`, run `python3 wide_production_source/audit_export.py wide_production_source/export` from its extracted archive. Running `python3 scripts/check_tables.py` from the repository root performs both archive checks. Checking the mathematical theorem uses the published Lean sources and requires no search.

[Reproduction instructions](../../docs/reproduction.md) · [Original archive fingerprints](../../receipts/upstream-sources.json)
