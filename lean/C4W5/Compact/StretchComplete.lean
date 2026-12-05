import C4W5.Compact.StretchRoutes
import C4W5.Compact.STopZero
import SG3LongPacked.Main
import SG5LongPacked.Main
import SGZLongPacked.Main

/-! Final unbounded source route. `Top m` is proved analytically by `STopZero`
    (`∀ m ≥ 3`, 0 shards); the remaining long-range families import their checked Main modules. -/
namespace C4W5.Compact

theorem stretch_families : StretchFamilies :=
  stretch_families_of
    STopZero.top_all_ge3
    SG3LongPacked.g3_all
    SG5LongPacked.g5_tight
    SG5LongPacked.g5_mid
    SGZLongPacked.g5_wide

#print axioms stretch_families
end C4W5.Compact
