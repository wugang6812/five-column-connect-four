import C4W5.OddCompact.Helpers

/-!
# Height-5 White `11` Exact Certificate (`TinyFive`)

Freshly synthesized 71-row exact certificate (`H = 5`, move sequence `11`) for White
after Black opens in column `1` (0-based), replacing all legacy `H = 5` tables.
At `H = 5`, Black's opening `1` and White's responses after Black `0`/`2`/`4` are
discharged directly by the uniform `D = 4, L = 5` blind roof books (`books.blackB1`,
`books.whiteB0`, `books.whiteB2`), leaving only the `11` branch for `TinyFive`.
Reproducible bit-for-bit from `tools/synth5.cpp` (`-DHEIGHT=5`, arguments `1 2 11`).
-/

namespace C4W5.OddCompact
open Connect4.NarrowBoards C4W5 C4W5Gen

set_option maxHeartbeats 8000000

def tinyFiveWord : Nat := 0xd3b0dcf558731320f00b5b1d2c93d35592ea00b5b1968e29fe16196009776241ec9ada6709005ac2224b8a0cbfe6b003cc3181f6ecf06b56003cc3181f6ecb17a20003cc2dbe45f5bac565003cc2dbe45b97c3a11001f000cc7adb00c1c2001ec3e0c3416ddb0df001ec3e0c33f8de15de001e876974fb4753973001e875a6db83791e0d001e872d57f66aceabf001e872d39e7e865af1001e872d39e60864e28001e4acc7e054050fa3001e4ac51ff6f8e7c9c001e4ac501e8767eccd001e4ac4fe267a34ef4001e4ac4fa64aa3e1a3001e4ac4f6a2d98e8d500013d1fab88415aaed00013d1f8d79bef22bd00013ce370804de255100013ce37078ce00c4f00013ce3526a4b97a5b00013ce352668b9e2b100013ce3526480031570000c45e1d39d5040de0000c421e2269dc0ded0000883218cd92d2ffe0000883218cbb2d94fd000087f5ddba5f8610b000087f5ddb87f31100000087d7c030c5a9af8000087d7c02ee554b6900004c3340b1edab82e00004c3340b1c21176b00004c3340ae021813800004bbad20b3c7b90400004bbaca8b87683b500004bbaca879bd456c00004bbaca876c4b89200004bbaca858c4aa3100004babc3445c89d2c00004b8d9e3725b219b00004b7eb50687a115600004b7e96fbc9210a200004b7e96f8053893600004b7e8f7fa85be0d00004b7e8f78287a68300004b7e8f74649166600004b7e8f7258f623600004b6f883128e193400004b6f80ad8b81fb100004b6f80ad87e6a2700004b6f7cebbad25d900000f255eb7afcfae100000f255eb5cbdf47700000f1dd39370e435700000f1dd39190e2ea400000f1675831ddfbbd00000f1657749b76bec00000f164ff2dad155700000f164ff0fad009000000f164c3c49fce8100000f164c34ca1b30e00000f164c310a219e500000f164c2f2a20455

noncomputable def tinyFiveDag : CTree := read76 tinyFiveWord 7 0 71

theorem tinyFiveChecked : treeAllOK (checkRealWhite 5 tinyFiveDag) tinyFiveDag = true := by
  decide +kernel

theorem playM : SafeP 5 .white (playList (emptyBoard 5) .black [1, 1]) :=
  safe_real_odd_white tinyFiveDag [1, 1] ⟨0, 1, 0, 0, 0, 0, 2, 0, 0, 0⟩
    (by decide +kernel) tinyFiveChecked (by decide +kernel)

theorem b1_white_five : CanAvoidLoss 5 .white (play (emptyBoard 5) 1 .black) :=
  safeP_me_step (first_turn 1) (e := 1) (by unfold Legal; decide +kernel) playM

end C4W5.OddCompact
