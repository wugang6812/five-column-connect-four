import C4W5.Compact.LongWallZero.RelayRow

/-! Two tall columns can always take each other's cap. With the fifth
    column full, file four reaches the winning row before its own cap. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)

def Twinned (R : B5) := (R 1).length%2 = (R 2).length%2
def Twins (i j : Fin 5) := (i=1 ∧ j=2) ∨ (i=2 ∧ j=1)

lemma twin_cap (hh : H%2=0) (f : Valid H R) (tie : Twinned R)
    (cap : (R i).length+1=H) (which : i=1 ∨ i=2) :
    ∃ j, Legal H (play R i .white) j ∧ Twins i j := by
  have h2 := f 1
  have h3 := f 2
  unfold Twinned at tie
  rcases which with rfl|rfl
  · exact ⟨2,by simp [Legal,play_len]; omega,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨1,by simp [Legal,play_len]; omega,.inr ⟨rfl,rfl⟩⟩

lemma twin_next (tie : Twinned R) (sel : i=j ∨ Twins i j ∨ (i=4 ∧ j=3)) :
    Twinned (after R i j) := by
  unfold Twinned at *
  rcases sel with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp [size]; first | omega | (split_ifs <;> omega)

lemma safe_round {q : Nat} (s : Core H b R) (x : Held R 2 (2*b)) (h : (R 3).length<2*b)
    (g : Legal H R i) (_l : Legal H (play R i .white) j)
    (m : Mark b q R) (c5 : q≤(R 4).length) (c3 : q≤(R 2).length)
    (c4 : i=3 → (R 3).length+2≤q ∨ (R 3).length%2=1) :
    ¬HasFour H (after R i j) .white ∧ Clean (after R i j) ∧ Mark b q (after R i j) := by
  have wall : 2*b < (R 1).length := stone_bound _ _ _ s.wall
  have first := s.first
  have lo : Low b q i.val (R i).length := by
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [Low] at c4 ⊢ <;> omega
  have z := raiseW m i lo
  have c := cleanW s.clean s.top g
  have good := quiet_ext (H:=H) z c (.inr ⟨by rw [play_len];split <;> omega,retained x i⟩)
  refine ⟨fun bad => good (hasFour_play_other (by decide) bad),?_,fun _ _ t => z _ _ (old t)⟩
  rintro a y pos ⟨p,q,r⟩
  exact c _ _ pos ⟨old p,old q,old r⟩

theorem tall_row (hh : H%2=0) (hi : 2*b+2≤H) {R : B5} (s : Core H b R)
    (x : Held R 2 (2*b)) (y : Aim R 3 (2*b)) (z : Held R 4 (2*b))
    (tie : Twinned R) (h4 : (R 3).length%2=1) (h5 : (R 4).length=H) :
    Safe H R := by
  by_cases hit : 2*b < (R 3).length
  · exact row s hi x (y hit) z
  have h : (R 3).length < 2*b := by omega
  have first := s.first
  refine safe_white_reply s.turn ⟨3,by unfold Legal; omega⟩ ?_
  intro i g
  have len : (R i).length < H := g
  obtain ⟨j,l,sel⟩ : ∃ j, Legal H (play R i .white) j ∧
      (i=j ∨ ((R i).length+1=H ∧ Twins i j)) := by
    by_cases cap : (R i).length+1=H
    · have which : i=1 ∨ i=2 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
      obtain ⟨j,l,t⟩ := twin_cap hh s.valid tie cap which
      exact ⟨j,l,.inr ⟨cap,t⟩⟩
    · exact ⟨i,by unfold Legal;rw [play_len_self];omega,.inl rfl⟩
  obtain ⟨q,c3,c5,m⟩ := s.mark
  obtain ⟨ok,c,m'⟩ := safe_round s x h g l m c5 c3 (fun _ => .inr h4)
  have sel' : i=j ∨ Twins i j ∨ (i=4 ∧ j=3) := sel.imp_right (fun t => .inl t.2)
  have top := topAfter s.top i j (sel.imp_right (fun t => .inl t.1))
  have step : Core H b (after R i j) := by
    refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn i) j,
      ok,c,top,⟨q,le_trans c3 (grown ..),le_trans c5 (grown ..),m'⟩,?_,keep s.wall ..⟩
    rcases sel with rfl|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp [size] <;> (try split_ifs) <;> omega
  refine ⟨j,l,tall_row hh hi (R:=after R i j) step (keep x ..) (aim y i j (by omega)) (keep z ..)
    (twin_next tie sel') ?_ ?_⟩
  all_goals rcases sel with rfl|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    (try simp [size]) <;> (try split_ifs) <;> first | omega | (subst i; omega)
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Relay
