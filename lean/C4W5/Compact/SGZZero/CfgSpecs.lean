import C4W5.Compact.SGZZero.Geometry
import C4W5.Compact.SGZZero.Z0Bank
import C4W5.Compact.SGZZero.Z1Bank

/-!
# `SGZZero` `CfgSpec` Kernel Proofs (`z0_spec`, `z1_spec`)

Verifies by `decide +kernel` (zero `sorry`, zero `native_decide`, strictly `[propext]`) that
both `Z0.cfg` (`N=14, fix`) and `Z1.cfg` (`N=16, stretch`) satisfy every geometric,
bitmask, `wAt`, `W0`/`W1`, `TL`, and `B` invariant in `checkCfgSpec`.
-/

namespace C4W5.Compact.SGZZero

set_option maxHeartbeats 0

theorem z0_spec : checkCfgSpec Z0.cfg = true := by decide +kernel
theorem z1_spec : checkCfgSpec Z1.cfg = true := by decide +kernel

#print axioms z0_spec
#print axioms z1_spec

end C4W5.Compact.SGZZero
