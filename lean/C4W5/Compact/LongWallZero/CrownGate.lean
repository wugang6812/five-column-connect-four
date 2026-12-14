import C4W5.Compact.LongWallZero.CrownSpots

/-! A fourth-file advance presents a dilemma. On a short first file
    Black threatens to win immediately. Once the low diagonal is blocked,
    Black can transfer to file five and claim file four. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)

structure Crown (H b : Nat) (R : B5) : Prop where
  s : Core H b R
  a : Anchors b R
  m : Mark b (2*b-2) R
  e : Sparse b H R
  tie : Twinned R
  h4 : (R 3).length%2=0
  h5 : (R 4).length%2=1
  right : 2*b-1≤(R 4).length
  small : (R 3).length≤6
  lag : (R 3).length≤(R 0).length+4
  first : Aim R 0 3
  fourth : ∀ y, y<6 → y%2=1 → Aim R 3 y
  last : Aim R 4 (2*b)

lemma Crown.high (p : Crown H b R) : Held R 2 (2*b) :=
  p.a.center _ (by omega) (by omega)

lemma Crown.step (p : Crown H b R) (hb : 5≤b)
    (g : Legal H R i) (l : Legal H (play R i .white) j)
    (cases : i=j ∨ (i≠0 ∧ j≠0 ∧ (R i).length+1=H)) :
    Core H b (after R i j) ∧ Mark b (2*b-2) (after R i j) := by
  have h3 := stone_bound _ _ _ p.high
  have h4 := p.small
  have h5 := p.right
  exact p.s.stepAt g l (cases.imp_right (fun h => ⟨h.1,h.2.1,.inl h.2.2⟩)) (.inr (by omega))
    (by omega) (by omega) p.m (fun _ => .inl (by omega))

lemma Crown.last_cap (p : Crown H b R) (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (g : Legal H R 4) (cap : (R 4).length+1=H) :
    Legal H (play R 4 .white) 3 ∧ Safe H (after R 4 3) := by
  have h4 := p.small
  have even := p.h4
  have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
  refine ⟨l,tall_row hh hi (p.step hb g l (.inr ⟨by decide,by decide,cap⟩)).1
    (keep p.high ..) ?_ (keep (p.last (by omega)) ..) (twin_next p.tie (.inr (.inr ⟨rfl,rfl⟩)))
    ?_ ?_⟩
  all_goals simp [Aim,size]; omega

lemma Crown.punish (p : Crown H b R) (hb : 5≤b) (hi : 2*b+2≤H)
    (g : Legal H R i) (ne : i≠0) (ready : (R 3).length=(R 0).length+4) :
    Legal H (play R i .white) 0 ∧ Safe H (after R i 0) := by
  have h4 := p.small
  have h5 := p.right
  have h3 := stone_bound _ _ _ p.high
  have even := p.s.first
  let y := (R 0).length
  have m : y≤2 ∧ y%2=0 := by unfold y;omega
  have l : Legal H (play R i .white) 0 := by rw [Legal,play_len,ite_eq_right (Ne.symm ne)];omega
  have ok := (safe_round p.s p.high (by omega) g l p.m (by omega) (by omega)
    (fun _ => .inl (by omega))).1
  have a : Held (after R i 0) 0 y := by
    simp [Held,after,play_eq,play_ne _ _ _ _ (Ne.symm ne),stone_append,y]
  have z2 := keep (p.a.wall (y+1) (by omega) (by omega)) i 0
  have z3 := keep (p.a.center (y+2) (by omega) (by omega)) i 0
  have z4 := keep (p.fourth (y+3) (by omega) (by omega) (by unfold y;omega)) i 0
  refine ⟨l,safeFor_of_blackFour ok (.inr (.inr (.inl ⟨0,(y:Int),?_⟩)))⟩
  intro k
  fin_cases k
  · exact cell a (by omega)
  · simpa using cell z2 (H:=H) (by omega)
  · simpa using cell z3 (H:=H) (by omega)
  · simpa using cell z4 (H:=H) (by omega)

lemma Crown.next (p : Crown H b R) (hb : 5≤b) (g : Legal H R i)
    (l : Legal H (play R i .white) j)
    (cases : i=j ∨ ((R i).length+1=H ∧ Twins i j))
    (allow : i=3 → (R 0).length<4 ∧ (R 3).length<(R 0).length+4) :
    Crown H b (after R i j) := by
  have even := p.s.first
  have h4 := p.h4
  have h5 := p.h5
  have small := p.small
  have lag := p.lag
  have sel : i=j ∨ (i≠0 ∧ j≠0 ∧ (R i).length+1=H) := by
    rcases cases with eq|⟨cap,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact .inl eq
    all_goals exact .inr ⟨by decide,by decide,cap⟩
  obtain ⟨s,m⟩ := p.step hb g l sel
  refine ⟨s,p.a.next ..,m,p.e.next g (cases.imp_right And.left),
    twin_next p.tie (cases.imp_right (fun t => .inl t.2)),?_,?_,le_trans p.right (grown ..),?_,?_,
    aim p.first i j (by omega),fun y r o => aim (p.fourth y r o) i j (by omega),
    aim p.last i j (by omega)⟩
  all_goals rcases cases with rfl|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    simp [size] <;> (try split_ifs) <;> omega

end Phase5.Relay
