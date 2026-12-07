import C4W5.Compact.SG5Zero.Geometry
import C4W5.Compact.SG5Zero.C0Bank
import C4W5.Compact.SG5Zero.C1Bank
import C4W5.Compact.SG5Zero.C2Bank
import C4W5.Compact.SG5Zero.C3Bank

namespace C4W5.Compact.SG5Zero

theorem c0_spec : checkCfgSpec C0.cfg = true := by decide +kernel
theorem c1_spec : checkCfgSpec C1.cfg = true := by decide +kernel
theorem c2_spec : checkCfgSpec C2.cfg = true := by decide +kernel
theorem c3_spec : checkCfgSpec C3.cfg = true := by decide +kernel

#print axioms c0_spec
#print axioms c1_spec
#print axioms c2_spec
#print axioms c3_spec

end C4W5.Compact.SG5Zero
