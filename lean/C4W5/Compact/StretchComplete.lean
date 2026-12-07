import C4W5.Compact.StretchRoutes
import C4W5.Compact.STopZero
import C4W5.Compact.SG5Zero
import C4W5.Compact.SGZZero
import SG3LongPacked.Main

/-! Final unbounded source route. `Top m` is proved analytically by `STopZero`
    (`∀ m ≥ 3`, 0 shards); `g5_tight` and `g5_mid` are proved by `SG5Zero`
    (60 kernel-checked projection shards replacing 697-shard `SG5LongPacked`);
    `g5_wide` is proved by `SGZZero` (77 kernel-checked projection shards
    replacing 787-shard `SGZLongPacked`); `G 3` imports `SG3LongPacked.Main`. -/
namespace C4W5.Compact

theorem stretch_families : StretchFamilies :=
  stretch_families_of
    STopZero.top_all_ge3
    SG3LongPacked.g3_all
    SG5Zero.g5_tight
    SG5Zero.g5_mid
    SGZZero.g5_wide

#print axioms stretch_families
end C4W5.Compact
