import C4W5.Edge.UnifiedKernel

namespace Grand.Switch
open Connect4 (Player)
open Connect4.NarrowBoards C4W5 C4W5.PackedBank Grand.Kernel
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.deprecated false

/-- Credit is charged at an unfinished Black reply only if cover is legal. -/
def charge (H : Nat) (W : Board 5) (w e : Fin 5) : Nat :=
  if e=w ∨ ¬(W w).length<H then 0 else 1

/-- At most n future White rounds on the actual board. A Black four is free. -/
def Holds (H : Nat) : Nat → Nat → Board 5 → Prop
  | 0,_,_ => True
  | n+1,b,R => ¬HasFour H R .white ∧ (HasFour H R .black ∨ BoardFull H R ∨
      ∀ w, Legal H R w → let W := play R w .white
      ¬HasFour H W .white ∧ (BoardFull H W ∨ ∃ e, Legal H W e ∧
        (HasFour H (play W e .black) .black ∨ (charge H W w e≤b ∧
           Holds H n (b-charge H W w e) (play W e .black)))))

def CanWithCredit (H b : Nat) (R : Board 5) := ∀ n, Holds H n b R
def Mate (H : Nat) (R : Board 5) := ¬HasFour H R .black ∧
  ∃ w, Legal H R w ∧ HasFour H (play R w .white) .white
def Step (H : Nat) (I : Board 5 → Nat → Prop) (R : Board 5) (b : Nat) :=
  ¬HasFour H R .black ∧ ∃ w, Legal H R w ∧
    let W := play R w .white
    HasFour H W .white ∨ ((∃ e, Legal H W e) ∧ ∀ e, Legal H W e →
      let B := play W e .black
      ¬HasFour H B .black ∧ (charge H W w e≤b → I B (b-charge H W w e) ∨ Mate H B))

private theorem not_full {H : Nat} {R : Board 5} {c : Fin 5} (l : Legal H R c) :
    ¬BoardFull H R := by intro f; have hh:=f c; unfold Legal at l; omega

theorem forces {H : Nat} {I : Board 5 → Nat → Prop}
    (steps : ∀ R b, I R b → Step H I R b)
    {R : Board 5} {b : Nat} (valid : Valid H R) (root : I R b) : ¬ CanWithCredit H b R := by
  have bad (n : Nat) : ∀ R b, Valid H R → I R b ∨ Mate H R →
      5*H < totalStones R+n → ¬Holds H n b R := by
    induction n with
    | zero =>
      intro A b hv _ bound
      have a:=hv 0; have c:=hv 1; have d:=hv 2; have e:=hv 3; have f:=hv 4
      simp only [totalStones,Fin.sum_univ_five,Nat.add_zero] at bound
      omega
    | succ n ih =>
      intro A b hv why bound safe
      have step : Step H I A b := by
        rcases why with mem|⟨nb,w,l,won⟩
        · exact steps A b mem
        · exact ⟨nb,w,l,Or.inl won⟩
      obtain ⟨nb,w,l,answer⟩:=step
      have white:=((safe.2.resolve_left nb).resolve_left (not_full l)) w l
      rcases answer with yes|⟨⟨someFree,one⟩,all⟩
      · exact white.1 yes
      · obtain ⟨e,le,win|⟨pay,continues⟩⟩:=white.2.resolve_left (not_full one)
        · exact (all e le).1 win
        · apply ih _ _ (play_valid (play_valid hv l) le) ((all e le).2 pay) _ continues
          rw [totalStones_play,totalStones_play]; omega
  intro safe
  exact bad (5*H+1) R b valid (Or.inl root) (by omega) (safe _)

def legalB (H : Nat) (p : Pos) (c : Fin 5) := Nat.blt (p.ht c.val) H
theorem legal_eq {H : Nat} {p : Pos} {c : Fin 5} : legalB H p c=true ↔ Legal H p.toBoard c := by
  simp [legalB,Legal,Pos.height,Nat.blt_eq]
def any5 (f : Fin 5 → Bool) := f 0 || f 1 || f 2 || f 3 || f 4
def all5 (f : Fin 5 → Bool) := f 0 && f 1 && f 2 && f 3 && f 4
private theorem any5_sound {f : Fin 5 → Bool} (h : any5 f=true) : ∃ c,f c=true := by
  simp only [any5,Bool.or_eq_true] at h
  rcases h with ((((h|h)|h)|h)|h)
  exacts [⟨0,h⟩,⟨1,h⟩,⟨2,h⟩,⟨3,h⟩,⟨4,h⟩]
private theorem all5_sound {f : Fin 5 → Bool} (h : all5 f=true) (c : Fin 5) : f c=true := by
  simp only [all5,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,d⟩,e⟩,j⟩:=h
  fin_cases c <;> assumption

private theorem win_iff {H : Nat} {p : Pos} (wf : p.WF H) (pl : Player) :
    p.hasFourQ pl=true ↔ HasFour H p.toBoard pl := by rw [Pos.hasFourQ_eq]; exact hasFourF_iff wf pl

def mateB (p : Pos) := any5 fun c => legalB 8 p c && (p.push c.val .white).hasFourQ .white
private theorem mate_sound {p : Pos} (wf : p.WF 8) (nb : ¬HasFour 8 p.toBoard .black)
    (h : mateB p=true) : Mate 8 p.toBoard := by
  obtain ⟨w,hw⟩:=any5_sound h
  simp only [Bool.and_eq_true] at hw
  have l:=legal_eq.mp hw.1
  refine ⟨nb,w,l,?_⟩
  rw [←Pos.toBoard_push wf]
  exact (win_iff (Pos.WF_push wf w .white ((Nat.blt_eq).mp hw.1)) .white).mp hw.2

def radix := 2^50
def position (x : Nat) := unpackPos 8 9 (x/32*3125)
def budget (x : Nat) := x%32/5
def choice (x : Nat) : Fin 5 := ⟨x%32%5,Nat.mod_lt _ (by decide)⟩
def Rel (t : Bank) (A : Board 5) (b : Nat) := ∃ x,
  Contains radix t x ∧ (position x).toBoard=A ∧ b≤budget x
def mem (t : Bank) (p : Pos) (b : Nat) : Bool :=
  match find radix 32 (key 8 9 p zero) t with
  | none => false
  | some x => (position x).beq p && decide (b≤budget x)

theorem mem_sound {t : Bank} {p : Pos} {b : Nat} (h : mem t p b=true) : Rel t p.toBoard b := by
  unfold mem at h; split at h
  · cases h
  next x hit =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨x,find_sound hit,congrArg Pos.toBoard (Pos.eq_of_beq h.1),h.2⟩

def fee (a : Pos) (w e : Fin 5) := if e=w ∨ legalB 8 a w=false then 0 else 1
private theorem fee_eq (a : Pos) (w e : Fin 5) : fee a w e=charge 8 a.toBoard w e := by
  have iff : legalB 8 a w=false ↔ ¬Legal 8 a.toBoard w := by
    rw [←legal_eq]; cases legalB 8 a w <;> decide
  simp only [fee,charge,iff,Legal]

def blackCheck (t : Bank) (a : Pos) (w : Fin 5) (b : Nat) (e : Fin 5) : Bool :=
  if legalB 8 a e then
    forceP (a.push e.val .black) fun p =>
    !p.hasFourQ .black && (decide (b<fee a w e) || mem t p (b-fee a w e) || mateB p)
  else true

def row (t : Bank) (x : Nat) := forceP (position x) fun p =>
  let w:=choice x
  p.wfB 8 && !p.hasFourQ .black && legalB 8 p w &&
    (forceP (p.push w.val .white) fun a => a.hasFourQ .white ||
      (any5 (legalB 8 a) && all5 (blackCheck t a w (budget x))))

theorem step_sound {t : Bank} (ok : all radix (row t) t=true) :
    ∀ A b, Rel t A b → Step 8 (Rel t) A b := by
  rintro A b ⟨x,contained,rfl,small⟩
  have h:=all_sound ok contained
  simp only [row,forceP_eq,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true] at h
  obtain ⟨⟨⟨hw,nb⟩,lw⟩,wins|⟨free,choices⟩⟩:=h
  all_goals
    have wf:=Pos.wfB_sound hw
    have white:=choice x
    have wf1:=Pos.WF_push wf (choice x) .white (Nat.blt_eq.mp lw)
    have nwB : ¬HasFour 8 (position x).toBoard .black := by
      intro win; have yes:=(win_iff wf .black).mpr win; simp_all
    refine ⟨nwB,choice x,legal_eq.mp lw,?_⟩
    rw [←Pos.toBoard_push wf]
  · exact Or.inl ((win_iff wf1 .white).mp wins)
  · obtain ⟨j,lj⟩:=any5_sound free
    refine Or.inr ⟨⟨j,legal_eq.mp lj⟩,?_⟩
    intro e l
    have hb:=all5_sound choices e
    simp only [blackCheck,legal_eq.mpr l,ite_true,forceP_eq,Bool.and_eq_true,Bool.not_eq_true',
      Bool.or_eq_true,decide_eq_true_eq] at hb
    have wf2:=Pos.WF_push wf1 e .black (Nat.blt_eq.mp (legal_eq.mpr l))
    rw [←Pos.toBoard_push wf1]
    have no : ¬HasFour 8 (((position x).push (choice x).val .white).push e.val .black).toBoard .black := by
      intro win; have yes:=(win_iff wf2 .black).mpr win; simp_all
    refine ⟨no,?_⟩
    rw [←fee_eq]
    intro enough
    rcases hb.2 with (out|hit)|mate
    · omega
    · obtain ⟨y,hy,eq,byy⟩:=mem_sound hit
      exact Or.inl ⟨y,hy,eq,by omega⟩
    · exact Or.inr (mate_sound wf2 no mate)

theorem no_strategy {t : Bank} (ok : all radix (row t) t=true) (c : Fin 5)
    (rootHit : mem t (root c) 4=true) :
    ¬CanWithCredit 8 4 (play (emptyBoard 5) c .black) := by
  have run : Pos.run 8 Pos.empty .black [c]=some (root c) := by fin_cases c <;> decide +kernel
  obtain ⟨eq,_,_,wf⟩:=root_of_run' run
  change ¬CanWithCredit 8 4 (playList (emptyBoard 5) .black [c])
  rw [←eq]
  exact forces (step_sound ok) (fun j => (Pos.height _ j) ▸ (wf j.val).2) (mem_sound rootHit)

#print axioms no_strategy
end Grand.Switch
