import C4W5.Edge.CreditRules
import C4W5.Edge.CreditExits

namespace Grand.Credit
open Connect4 (Player)
open Connect4.NarrowBoards C4W5 C4W5.PackedBank Grand.Kernel Grand.LongZone Grand.Switch
open Rules
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.deprecated false

def At (k width : Nat) (t : Bank) (b : Nat) (A : Board 5) (l : Fin 5 → Lab) : Prop :=
  ∃ x, Contains (Rules.radix width) t x ∧ (Rules.pos k width x).toBoard=A ∧
    (labels k width x).fn=l ∧ credit x≤b

private theorem hit {k width b : Nat} {t : Bank} {p : Pos} {l : Lab5}
    (yes : member k width t b p l=true) : At k width t b p.toBoard l.fn := by
  unfold member at yes; rw [force_eq] at yes
  split at yes
  · cases yes
  next x found =>
    simp only [Bool.and_eq_true,Nat.ble_eq] at yes
    exact ⟨x,find_sound found,congrArg Pos.toBoard (Pos.eq_of_beq yes.1.2),
      congrArg Lab5.fn (Lab5.eq_of_beq yes.2),yes.1.1⟩

private theorem destination {k width b b' : Nat} {t u : Bank} {p : Pos} {l : Lab5}
    (budget : b≤b') (yes : dest k width t u b p l=true) : At k width t b' p.toBoard l.fn ∨ Exit k p.toBoard := by
  simp only [dest,Bool.or_eq_true] at yes
  rcases yes with yes|yes
  · obtain ⟨x,h,eq,el,cost⟩ := hit yes
    exact Or.inl ⟨x,h,eq,el,by omega⟩
  · exact Or.inr (Grand.Exits.exitB_sound yes)

private theorem each {f : Fin 5 → Bool} (h : all5 f=true) (w : Fin 5) : f w=true := by
  simp only [all5,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨x,y⟩,z⟩,u⟩,v⟩ := h
  fin_cases w <;> assumption

private theorem win {k : Nat} {p : Pos} (wf : p.WF k) (color : Player) :
    p.hasFourQ color=true ↔ HasFour k p.toBoard color := by rw [Pos.hasFourQ_eq]; exact hasFourF_iff wf color

private theorem fee_high (w e : Fin 5) :
    chooseFee true w.val e.val=(if e=w then 0 else 1) := by
  by_cases eq : e=w
  · subst e; simp [chooseFee]
  · have ne : e.val≠w.val := fun h => eq (Fin.ext h)
    simp [chooseFee,eq,ne]

private theorem fee_real {k : Nat} (a : Pos) (w e : Fin 5) :
    chooseFee (legalB k a w) w.val e.val = charge k a.toBoard w e := by
  by_cases same : e=w
  · subst e; simp [chooseFee,charge]
  · have ne : e.val≠w.val := fun h => same (Fin.ext h)
    by_cases cover : Legal k a.toBoard w
    · have yes := legal_eq.mpr cover
      change (a.toBoard w).length<k at cover
      simp [chooseFee,yes,charge,same,ne,cover]
    · have no : legalB k a w=false := Bool.eq_false_iff.mpr (fun h => cover (legal_eq.mp h))
      change ¬(a.toBoard w).length<k at cover
      simp [chooseFee,no,charge,same,cover]

theorem real {k : Nat} {op : Fin 5} {t u : Bank} (height : 0<k) (even : k%2=0)
    (ok : Rules.realChecked k op t u=true) : CanWithCredit k 5 (play (emptyBoard 5) op .black) := by
  simp only [Rules.realChecked,Bool.and_eq_true] at ok
  obtain ⟨rows,memberRoot⟩ := ok
  have run : Pos.run k Pos.empty .black [op]=some (root op) := by
    have yes : Nat.blt 0 k=true := Nat.blt_eq.mpr height
    fin_cases op <;> change (if Nat.blt 0 k=true then some _ else none)=_ <;> rw [if_pos yes] <;> rfl
  obtain ⟨eq,nw,nb,_⟩ := root_of_run' run
  have tmRoot : toMove (root op).toBoard=.white := by
    have total : (root op).total%2=1 := by fin_cases op <;> decide +kernel
    unfold toMove; rw [Pos.totalStones_eq,if_neg (by omega)]
  change CanWithCredit k 5 (playList (emptyBoard 5) .black [op]); rw [←eq]
  let I := fun R b => toMove R=.white ∧ ¬HasFour k R .white ∧ ¬HasFour k R .black ∧ At k (k+1) t b R zero.fn
  apply ofReplies (I := I) (fun _ _ h => h.2.1) _ ⟨tmRoot,nw,nb,hit memberRoot⟩
  rintro R b ⟨tm,nw,nb,x,has,veq,_,budget⟩ w legal
  subst R
  let p := Rules.pos k (k+1) x
  let a := p.push w.val .white
  let e := replyFin (code x) w.val
  let q := a.push e.val .black
  have raw := all_sound rows has
  have pair : p.wfB k=true ∧ all5 (rcol k t u (credit x) (code x) p)=true := by
    simpa only [Rules.rrow,forceP_eq,Bool.and_eq_true] using raw
  have wf := Pos.wfB_sound pair.1
  have wf1 : a.WF k := Pos.WF_push wf w .white (Nat.blt_eq.mp (legal_eq.mpr legal))
  have h := each pair.2 w
  have lw : legalB k p w=true := legal_eq.mpr legal
  simp only [rcol,lw,ite_true,forceP_eq,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true] at h
  have white : ¬HasFour k a.toBoard .white := by
    intro hw
    have yes := (win wf1 .white).mpr hw
    have no : a.hasFourQ .white=false := h.1
    rw [no] at yes; cases yes
  change ¬HasFour k (play p.toBoard w .white) .white ∧ _
  rw [←Pos.toBoard_push wf]; change ¬HasFour k a.toBoard .white ∧ _
  rcases h.2 with full|⟨legalE,won|⟨cost,more⟩⟩
  · exact ⟨white,Or.inl (Pos.fullF_sound full)⟩
  all_goals
    have le : Legal k a.toBoard e := legal_eq.mp legalE
    have wf2 : q.WF k := Pos.WF_push wf1 e .black (Nat.blt_eq.mp legalE)
    refine ⟨white,Or.inr ⟨e,le,?_⟩⟩
    rw [←Pos.toBoard_push wf1]
  · exact Or.inl ((win wf2 .black).mp won)
  · have fee := Nat.ble_eq.mp cost
    change chooseFee (legalB k a w) w.val e.val ≤ credit x at fee
    rw [fee_real] at fee
    change dest k (k+1) t u (credit x-chooseFee (legalB k a w) w.val e.val) q zero=true at more
    rw [fee_real] at more
    have d := destination (Nat.sub_le_sub_right budget (charge k a.toBoard w e)) more
    by_cases black : HasFour k q.toBoard .black
    · exact Or.inl black
    · right
      have atA : a.toBoard=play p.toBoard w .white := Pos.toBoard_push wf w .white
      have atQ : q.toBoard=play a.toBoard e .black := Pos.toBoard_push wf1 e .black
      have tm2 : toMove q.toBoard=.white := by rw [atQ,atA]; exact toMove_play_black (toMove_play_white tm w) e
      have nw2 : ¬HasFour k q.toBoard .white := by
        rw [atQ]; exact fun h4 => white (hasFour_play_other (by decide) h4)
      refine ⟨le_trans fee budget,?_⟩
      rcases d with state|done
      · exact Or.inl ⟨tm2,nw2,black,state⟩
      · exact Or.inr (leaf even (fun j => (Pos.height q j) ▸ (wf2 j.val).2) tm2 nw2 black done _)

#print axioms real

private theorem zone_column {t u : Bank} {p : Pos} (wf : p.WF 10) {l : Lab5} {rep b0 b : Nat}
    (budget : b0≤b) (c : Fin 5) (h : Rules.zcol t u b0 rep p l c=true) :
    PaidCol 10 b (fun n A k => At 10 12 t n A k ∨ Exit 10 A) p.toBoard l.fn c := by
  unfold Rules.zcol at h; rw [force_eq] at h
  have fn : l.fn c=natLab (l.get c.val) := rfl
  have upd : (l.set c.val 2).fn=Function.update l.fn c .dead := by rw [Lab5.fn_set]; rfl
  let e := replyFin rep c.val
  by_cases h0 : l.get c.val=0
  · rw [if_pos h0] at h
    refine ⟨fun _ lt => ?_,fun _ eq => ?_,fun odd => ?_⟩
    · rw [Pos.height] at lt
      rw [if_pos lt,forceP_eq] at h
      simp only [Bool.and_eq_true,Bool.not_eq_true',force_eq,Bool.or_eq_true,Nat.ble_eq] at h
      have wf1 := Pos.WF_push wf c .white lt
      rw [←Pos.toBoard_push wf]
      refine ⟨?_,?_⟩
      · intro white
        have yes := (win wf1 .white).mpr white
        rw [h.1] at yes
        cases yes
      rcases h.2 with won|⟨must,paid,out⟩
      · exact Or.inl (zWin_sound wf1 (e := e) won)
      · have price : chooseFee true c.val (replyOf rep c.val)=(if e=c then 0 else 1) := fee_high c e
        rw [price] at paid out
        refine Or.inr ⟨e,?_,by omega,zOut_sound (fun _ _ h => destination (by omega) h) wf1 out⟩
        rw [Pos.height]
        rcases must with he|le
        · left; apply Fin.ext; show replyOf rep c.val=c.val; simpa using he
        · exact Or.inr le
    · rw [Pos.height] at eq; rw [if_neg (by omega)] at h
      have reached := destination budget h
      rwa [upd] at reached
    · rw [fn,h0] at odd; simp [natLab] at odd
  · rw [if_neg h0] at h
    refine ⟨fun low => ?_,fun low => ?_,fun odd => ?_⟩
    · rw [fn] at low; unfold natLab at low; rw [if_neg h0] at low; split at low <;> cases low
    · rw [fn] at low; unfold natLab at low; rw [if_neg h0] at low; split at low <;> cases low
    · by_cases h1 : l.get c.val=1
      · rw [if_pos h1] at h
        simp only [Bool.or_eq_true,force_eq] at h
        rw [←upd]
        rcases h with full|won|out
        · exact Or.inl (Lab5.allDead_sound full)
        · exact Or.inr (Or.inl (zWin_sound wf (e := e) won))
        · exact Or.inr (Or.inr ⟨e,zOut_sound (fun _ _ h => destination budget h) wf out⟩)
      · rw [fn] at odd; unfold natLab at odd; rw [if_neg h0,if_neg h1] at odd; cases odd

theorem high {t u : Bank} {m : Nat} (hm : 6≤m) (ok : highChecked t u=true) :
    CanWithCredit (2*m) 5 (play (emptyBoard 5) 0 .black) := by
  simp only [highChecked,Bool.and_eq_true] at ok
  obtain ⟨rows,memRoot⟩ := ok
  have cert : ∀ b L l, At 10 12 t b L l → ∀ c,
      PaidCol 10 b (fun n A k => At 10 12 t n A k ∨ Exit 10 A) L l c := by
    rintro b _ _ ⟨x,has,rfl,rfl,budget⟩ c
    have row := all_sound rows has
    simp only [Rules.zrow,forceP_eq,Bool.and_eq_true] at row
    exact zone_column (Pos.wfB_sound row.1) budget c (each row.2 c)
  have run : Pos.run 10 Pos.empty .black [(0 : Fin 5)]=some (root 0) := by decide +kernel
  obtain ⟨eq,nw,nb,wf⟩ := root_of_run' run
  change CanWithCredit (2*m) 5 (playList (emptyBoard 5) .black [0]); rw [←eq]
  have wh := Pos.WF_mono wf (show 10≤2*m by omega)
  have ⟨he,ht⟩ := Pos.discB_sound (H := 2*m) wf (show (root 0).discB 10=true by decide +kernel)
  have tr : trunc 10 (root 0).toBoard=(root 0).toBoard := by
    funext c; simp only [trunc]; exact List.take_of_length_le (by rw [Pos.height]; exact (wf c.val).2)
  have down : ∀ color, HasFour (2*m) (root 0).toBoard color → HasFour 10 (root 0).toBoard color := by
    intro color h; rw [←hasFourF_iff wh] at h; exact (hasFourF_iff wf color).mp h
  apply zoneSafe (by decide) (by omega) (by omega) cert
  refine ⟨?_,fun h => nw (down _ h),fun h => nb (down _ h),he,ht,?_,Or.inl ?_⟩
  · have odd : (root 0).total%2=1 := by decide +kernel
    unfold toMove; rw [Pos.totalStones_eq,if_neg (by omega)]
  · intro c; rw [Pos.height]; exact (wh c.val).2
  · have equal : labs (2*m) 10 (root 0).toBoard=zero.fn := by
      funext c; simp only [labs,labOf,Lab5.fn]
      rw [if_pos (by rw [Pos.height]; exact (wf c.val).2)]
      fin_cases c <;> rfl
    rw [tr,equal]; exact hit memRoot

#print axioms high
end Grand.Credit
