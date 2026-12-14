import C4W5.OddCompact.OddCompactInterface
import C4W5.OddCompact.Cert.PackedBlackB1
import C4W5.OddCompact.Cert.PackedWhiteB2
import C4W5.OddCompact.Cert.PackedWhiteB0
import C4W5.OddCompact.Cert.PackedBind1202
import C4W5.OddCompact.Cert.PackedBind1211
import C4W5.OddCompact.Cert.PackedBind1242
import C4W5.OddCompact.Cert.PackedBindSide
import C4W5.OddCompact.Cert.PackedBind123133

/-!
# Standalone Compact 5-Column All-Odd-Height Connect Four Draw Proof

Combines the decoupled `C4W5.OddCompact` base (including the 71-row `TinyFive` `H = 5`
branch and `SevenAtFive`/`HighClaim`/`NineCenter`/`WingSides` shards) with the 8 compact
128-bit `Nat`-packed `BlkTree` blind DAG certificates (`23,959` DAG nodes across
10 roots) to prove unconditionally that 5-column Connect Four is a draw at every
odd board height `2 * m + 1`.

Zero 7-column dependencies, zero sealed lookup tables; kernel-verified using
standard Lean foundational logic only.
-/

namespace C4W5.OddCompact

/-- The 10 bit-packed `D = 4, L = 5` blind roof certificates. -/
theorem oddBlindBooks : OddBlindBooks where
  blackB1 := bookBlackB1
  whiteB2 := bookWhiteB2
  whiteB0 := bookWhiteB0
  b1202   := bookBind1202
  b1211   := bookBind1211
  b1242   := bookBind1242
  b122211 := bookBind122211
  b123102 := bookBind123102
  b123133 := bookBind123133
  b123142 := bookBind123142

/-- Every odd-height 5-column Connect Four board (`H = 2 * m + 1`) is a draw. -/
theorem five_all_odd_draw :
    ∀ m : Nat, Connect4.NarrowBoards.IsDraw (2 * m + 1) (Connect4.NarrowBoards.emptyBoard 5) :=
  five_all_odd_draw_of oddBlindBooks

end C4W5.OddCompact
