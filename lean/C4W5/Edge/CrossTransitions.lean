import C4W5.Edge.CrossGeometry

namespace Grand.Cross
open Connect4 (Player)
open Connect4.NarrowBoards
set_option maxHeartbeats 1000000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

inductive Side | left | right deriving DecidableEq
def Side.col : Side → Fin 5 | .left => 1 | .right => 4
def Side.other : Side → Side | .left => .right | .right => .left

theorem five (x : Fin 5) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by
  fin_cases x <;> decide

inductive Phase
  | start
  | pair (first : Side)
  | closed (first live : Side) (cut : Nat)

def Phase.marker : Phase → Marker
  | .start => initial
  | .pair q => openPair q.col
  | .closed q p z => closedPair q.col p.col z

def config (m : Nat) (s : Shape) (h : Fin 5 → Nat) : Phase → Prop
  | .start => h 1=2*s.i ∧ h 4=2*s.i
  | .pair _ => 2*s.i<h 1 ∧ h 1%2=1 ∧ 2*s.i<h 4 ∧ h 4%2=1
  | .closed _ p z => 2*s.i<z ∧ z%2=1 ∧ z<h p.col ∧ h p.col%2=0 ∧ h p.other.col=2*m

structure Ready (m : Nat) (s : Shape) (st : Phase) (h : Fin 5 → Nat) : Prop where
  a : 2*s.a≤h 0
  c : 2*s.c≤h 3
  evenA : h 0%2=0
  evenC : h 3%2=0
  mid : h 2=2*m
  top : config m s h st
  upper : ∀ x, h x≤2*m

def addOne (h : Fin 5 → Nat) (x : Fin 5) (j : Fin 5) :=
  if j.val=x.val then h j+1 else h j

theorem ink_drop (s : Shape) (g : Marker) (h : Fin 5 → Nat) (x : Fin 5) :
    play (board s g h) x (ink s g x (h x)) = board s g (addOne h x) := by
  funext j
  by_cases e : j=x
  · subst j; simp [play,board,addOne,word_next]
  · have v : j.val≠x.val := fun z => e (Fin.ext z)
    simp [play,board,addOne,e,v]

def tallStep (m : Nat) (st : Phase) (h : Fin 5 → Nat) (t : Side) : Phase × Fin 5 :=
  match st with
  | .start => (.pair t,t.other.col)
  | .pair q => if h t.col+1=2*m then (.closed q t.other (h t.other.col),t.other.col)
               else (st,t.col)
  | .closed .. => (st,t.col)

def action (m : Nat) (st : Phase) (h : Fin 5 → Nat) (x : Fin 5) : Phase × Fin 5 :=
  if x.val=1 then tallStep m st h .left else
  if x.val=4 then tallStep m st h .right else (st,x)

theorem reink {m : Nat} {s : Shape} {st : Phase} {h : Fin 5 → Nat}
    (r : Ready m s st h) (x : Fin 5) :
    board s st.marker h = board s (action m st h x).1.marker h := by
  rcases st with _ | q | ⟨q,p,z⟩
  · obtain ⟨u,v⟩:=r.top
    rcases five x with rfl|rfl|rfl|rfl|rfl <;> simp [action,tallStep,Side.col,Phase.marker]
    all_goals apply begin_cross s h _ u v
  · rcases five x with rfl|rfl|rfl|rfl|rfl <;> simp [action,tallStep,Side.col,Side.other]
    · by_cases cap : h 1+1=2*m
      · simpa [cap,Phase.marker,Side.col] using finish_cross s h q.col 4 (Or.inr rfl)
      · simp [cap]
    · by_cases cap : h 4+1=2*m
      · simpa [cap,Phase.marker,Side.col] using finish_cross s h q.col 1 (Or.inl rfl)
      · simp [cap]
  · rcases five x with rfl|rfl|rfl|rfl|rfl <;> simp [action,tallStep,Side.col]

theorem validCut {m : Nat} {s : Shape} {st : Phase} {h : Fin 5 → Nat}
    (r : Ready m s st h) : cutOK s st.marker := by
  have conf:=r.top
  cases st <;> simp [cutOK,Phase.marker,initial,openPair,closedPair,config] at * <;> tauto

theorem blackTurn {m : Nat} {s : Shape} {st : Phase} {h : Fin 5 → Nat}
    (r : Ready m s st h) : toMove (board s st.marker h) = .black := by
  have top:=r.top
  have a:=r.evenA; have c:=r.evenC; have mid:=r.mid
  simp only [toMove,totalStones,Fin.sum_univ_five,board,word_length]
  rcases st with _ | q | ⟨q,p,z⟩
  · simp [config] at top; rw [if_pos (by omega)]
  · simp [config] at top; rw [if_pos (by omega)]
  · cases p <;> simp [config,Side.col,Side.other] at top <;> rw [if_pos (by omega)]

private theorem addBound {h : Fin 5 → Nat} {m : Nat}
    (all : ∀ j,h j≤2*m) (x : Fin 5) (l : h x<2*m) : ∀ j,addOne h x j≤2*m := by
  intro j; by_cases eq : j=x
  · subst j; simp [addOne]; omega
  · have v : j.val≠x.val := fun z => eq (Fin.ext z)
    simpa [addOne,v] using all j

private theorem heights {m : Nat} {s : Shape} {st : Phase} {h : Fin 5 → Nat}
    (r : Ready m s st h) (x : Fin 5) (legal : h x<2*m) :
    let (next,e):=action m st h x
    addOne h x e<2*m ∧
    2*s.a≤addOne (addOne h x) e 0 ∧ 2*s.c≤addOne (addOne h x) e 3 ∧
    addOne (addOne h x) e 0%2=0 ∧ addOne (addOne h x) e 3%2=0 ∧
    addOne (addOne h x) e 2=2*m ∧ config m s (addOne (addOne h x) e) next := by
  obtain ⟨ha,hc,pa,pc,hm,conf,upper⟩:=r
  have u1:=upper 1; have u4:=upper 4
  rcases st with _ | q | ⟨q,p,z⟩
  · rcases five x with rfl|rfl|rfl|rfl|rfl <;> norm_num [action,tallStep,Side.col,Side.other,config,addOne] at * <;> omega
  · rcases five x with rfl|rfl|rfl|rfl|rfl <;> norm_num [action,tallStep,Side.col,Side.other,config,addOne] at *
    all_goals try omega
    · by_cases cap : h 1+1=2*m <;> simp [cap,config,addOne,Side.col,Side.other] <;> omega
    · by_cases cap : h 4+1=2*m <;> simp [cap,config,addOne,Side.col,Side.other] <;> omega
  · cases p <;> rcases five x with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [action,tallStep,Side.col,Side.other,config,addOne] at * <;> omega

theorem nextReady {m : Nat} {s : Shape} {st : Phase} {h : Fin 5 → Nat}
    (r : Ready m s st h) (x : Fin 5) (legal : h x<2*m) :
    let d:=action m st h x
    addOne h x d.2<2*m ∧ Ready m s d.1 (addOne (addOne h x) d.2) := by
  have hh:=heights r x legal
  generalize e : action m st h x = d at *
  obtain ⟨st',y⟩:=d
  obtain ⟨l,a,c,pa,pc,mid,top⟩:=hh
  exact ⟨l,a,c,pa,pc,mid,top,addBound (addBound r.upper x legal) y l⟩

@[simp] private theorem blackInk (s : Shape) (g : Marker) (x y : Nat) :
    ink s g x y=.black ↔ colorB s g x y := by unfold ink; split <;> simp_all
@[simp] private theorem whiteInk (s : Shape) (g : Marker) (x y : Nat) :
    ink s g x y=.white ↔ ¬colorB s g x y := by unfold ink; split <;> simp_all

private theorem startColors (m : Nat) (s : Shape) (h : Fin 5 → Nat) (t : Side)
    (conf : config m s h .start) :
    let (st,e):=tallStep m .start h t
    ink s st.marker t.col (h t.col)=.black ∧ ink s st.marker e (addOne h t.col e)=.white := by
  obtain ⟨l,r⟩:=conf
  cases t <;> norm_num [tallStep,Side.col,Side.other,l,r,addOne,Phase.marker,
    colorB,highB,openPair]

private theorem pairColors (m : Nat) (s : Shape) (h : Fin 5 → Nat) (q t : Side)
    (conf : config m s h (.pair q)) :
    let (st,e):=tallStep m (.pair q) h t
    ink s st.marker t.col (h t.col)=.black ∧ ink s st.marker e (addOne h t.col e)=.white := by
  obtain ⟨l,lp,r,rp⟩:=conf
  by_cases cap : h t.col+1=2*m
  all_goals
    cases t <;> cases q <;> simp [Side.col] at cap <;>
      norm_num [tallStep,Side.col,Side.other,cap,addOne,Phase.marker,colorB,highB,openPair,closedPair]
  all_goals first | omega | (split_ifs <;> omega)

private theorem closedColors (m : Nat) (s : Shape) (h : Fin 5 → Nat) (q p t : Side) (z : Nat)
    (conf : config m s h (.closed q p z)) (legal : h t.col<2*m) :
    let (st,e):=tallStep m (.closed q p z) h t
    ink s st.marker t.col (h t.col)=.black ∧ ink s st.marker e (addOne h t.col e)=.white := by
  obtain ⟨boundary,zp,gt,ev,full⟩:=conf
  cases t <;> cases p <;> cases q <;>
    norm_num [tallStep,Side.col,Side.other,addOne,Phase.marker,colorB,highB,closedPair] at *
  all_goals first | omega | (split_ifs <;> omega)

theorem dropColors {m : Nat} {s : Shape} {st : Phase} {h : Fin 5 → Nat}
    (r : Ready m s st h) (x : Fin 5) (legal : h x<2*m) :
    let (next,e):=action m st h x
    ink s next.marker x (h x)=.black ∧ ink s next.marker e (addOne h x e)=.white := by
  have tallRule (t : Side) (lt : h t.col<2*m) :
      let (st',e):=tallStep m st h t
      ink s st'.marker t.col (h t.col)=.black ∧ ink s st'.marker e (addOne h t.col e)=.white := by
    rcases st with _ | q | ⟨q,p,z⟩
    · exact startColors m s h t r.top
    · exact pairColors m s h q t r.top
    · exact closedColors m s h q p t z r.top lt
  have a:=r.a; have c:=r.c; have pa:=r.evenA; have pc:=r.evenC; have mid:=r.mid
  rcases five x with rfl|rfl|rfl|rfl|rfl
  · norm_num [action,addOne,colorB,Grand.Passive.band]; omega
  · exact tallRule .left legal
  · omega
  · norm_num [action,addOne,colorB,Grand.Passive.band]; omega
  · exact tallRule .right legal

end Grand.Cross
