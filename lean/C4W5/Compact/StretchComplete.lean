import C4W5.Compact.StretchRoutes
import C4W5.Compact.STopZero
import C4W5.Compact.LongWallZero
import SG3LongPacked.Main

/-! Final unbounded source route. `Top m` is proved analytically by `STopZero`
    (`∀ m ≥ 3`, 0 shards); `g5_tight`, `g5_mid`, and `g5_wide` are proved
    analytically by `LongWallZero` (`∀ H even, 5 ≤ b, 2 * b + 2 ≤ H → Safe H (G b)`,
    0 shards, 0 external tables, replacing both `SG5Zero` and `SGZZero`);
    `G 3` imports `SG3LongPacked.Main`. -/
namespace C4W5.Compact

theorem stretch_families : StretchFamilies :=
  stretch_families_of
    STopZero.top_all_ge3
    SG3LongPacked.g3_all
    LongWallZero.g5_tight
    LongWallZero.g5_mid
    LongWallZero.g5_wide

#print axioms stretch_families
end C4W5.Compact
