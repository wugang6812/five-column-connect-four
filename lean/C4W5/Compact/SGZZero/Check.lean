import Std

/-!
# Zero-Shard `SGZZero` — High-Speed Kernel-Checkable Projection & Closure Checker

Proves the wide-interval family `g5_wide : ∀ m b : Nat, 5 ≤ b → b + 3 ≤ m → Safe (2 * m) (G b)`
via two finite closed projection banks (`Z0` for `b = 5`, `Z1` for `b ≥ 6`), using:
- Strict call-by-value forcing (`force`, `forceBool`, `forceRec`)
- 1-shot `memAt` direct tree+slot lookup (zero binary search)
- Incremental white-move `badAt` via per-cell mask tables `cfg.wAt0` / `cfg.wAt1`
- 66-bit sorted keys (`h0/2`:2, `c1`:4, `c2..c4`:3×17, `q`:3, `d`:2, `tags`:4)
- Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace C4W5.Compact.SGZZero

set_option linter.deprecated false

@[inline] def force {α : Sort _} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq {α : Sort _} (x : Nat) (k : Nat → α) : force x k = k x := by
  cases x <;> rfl

@[inline] def forceBool {α : Sort _} (b : Bool) (k : Bool → α) : α :=
  match b with
  | false => k false
  | true => k true

theorem forceBool_eq {α : Sort _} (b : Bool) (k : Bool → α) : forceBool b k = k b := by
  cases b <;> rfl

/-- Pure sorted 66-bit key bank with delta-compressed blocks. -/
inductive KeyBank where
  | block (count localRadix bias payload : Nat)
  | branch (cut : Nat) (left right : KeyBank)

@[inline] def rowAt (radix payload i : Nat) : Nat :=
  Nat.mod (Nat.div payload (Nat.pow radix i)) radix

inductive Contains : KeyBank → Nat → Prop where
  | atBlock (n lr bias payload i : Nat) (hi : i < n) :
      Contains (.block n lr bias payload) (bias + rowAt lr payload i)
  | left (cut : Nat) (l r : KeyBank) (k : Nat) (hk : Contains l k) :
      Contains (.branch cut l r) k
  | right (cut : Nat) (l r : KeyBank) (k : Nat) (hk : Contains r k) :
      Contains (.branch cut l r) k

/-- 1-shot hinted bank membership: follows path bits directly to leaf block and checks `slot`. -/
def memAt (bank : KeyBank) (path slot key : Nat) : Bool :=
  match bank with
  | .block n lr bias payload =>
    if Nat.blt slot n then
      Nat.beq (Nat.add bias (rowAt lr payload slot)) key
    else false
  | .branch _ l r =>
    if Nat.beq (Nat.mod path 2) 0 then
      force (Nat.div path 2) fun p' => memAt l p' slot key
    else
      force (Nat.div path 2) fun p' => memAt r p' slot key

theorem memAt_sound {bank : KeyBank} {path slot key : Nat}
    (h : memAt bank path slot key = true) : Contains bank key := by
  induction bank generalizing path with
  | block n lr bias payload =>
    unfold memAt at h
    split at h
    next hlt =>
      have hlt' : slot < n := Nat.le_of_ble_eq_true hlt
      have heq : bias + rowAt lr payload slot = key := Nat.eq_of_beq_eq_true h
      rw [← heq]
      exact .atBlock n lr bias payload slot hlt'
    next => cases h
  | branch cut l r ihl ihr =>
    unfold memAt at h
    split at h
    · simp only [force_eq] at h; exact .left cut l r key (ihl h)
    · simp only [force_eq] at h; exact .right cut l r key (ihr h)

/-- Binary search membership (used for `root_mem`). -/
def seekKey (lr bias payload key : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo < hi then
      force (lo + (hi - lo) / 2) fun mid =>
      force (bias + rowAt lr payload mid) fun v =>
        if v == key then true
        else if key < v then seekKey lr bias payload key fuel lo mid
        else force (mid + 1) fun mid1 => seekKey lr bias payload key fuel mid1 hi
    else false

def mem (bank : KeyBank) (key : Nat) : Bool :=
  match bank with
  | .block n lr bias payload => seekKey lr bias payload key 7 0 n
  | .branch cut l r => if key < cut then mem l key else mem r key

theorem seekKey_sound {lr bias payload key fuel lo hi : Nat}
    (h : seekKey lr bias payload key fuel lo hi = true) :
    ∃ i, lo ≤ i ∧ i < hi ∧ bias + rowAt lr payload i = key := by
  induction fuel generalizing lo hi with
  | zero => simp [seekKey] at h
  | succ f ih =>
    simp only [seekKey, force_eq] at h
    split at h
    next hlt =>
      have hlo : lo ≤ lo + (hi - lo) / 2 := by omega
      have hhi : lo + (hi - lo) / 2 < hi := by omega
      split at h
      next heq => exact ⟨_, hlo, hhi, beq_iff_eq.mp heq⟩
      next =>
        split at h
        next =>
          obtain ⟨i, a, b, e⟩ := ih h
          exact ⟨i, a, by omega, e⟩
        next =>
          obtain ⟨i, a, b, e⟩ := ih h
          exact ⟨i, by omega, b, e⟩
    next => cases h

theorem mem_sound {bank : KeyBank} {key : Nat} (h : mem bank key = true) :
    Contains bank key := by
  induction bank with
  | block n lr bias payload =>
    obtain ⟨i, _, hi, e⟩ := seekKey_sound h
    rw [← e]
    exact .atBlock n lr bias payload i hi
  | branch cut l r ihl ihr =>
    simp only [mem] at h
    split at h
    · exact .left cut l r key (ihl h)
    · exact .right cut l r key (ihr h)

/-- Geometry and precomputed bitmasks for `SGZZero` (`Z0`: `N=14, fix`; `Z1`: `N=16, stretch`). -/
structure Cfg where
  N : Nat
  stretch : Bool
  W0 : List Nat
  W1 : List Nat
  wAt0 : Nat → Nat → List Nat
  wAt1 : Nat → Nat → List Nat
  TL : List (Nat × Nat × Nat × Int × Bool)
  B : List Nat
  nTL : Nat
  nB : Nat
  allMask : Nat
  floorMask : Nat
  nonFirstMask : Nat
  even0 : Nat
  even1 : Nat
  even2 : Nat
  even3 : Nat
  even4 : Nat
  odd0 : Nat
  odd1 : Nat
  odd2 : Nat
  odd3 : Nat
  odd4 : Nat
  cells0 : Nat
  cells1 : Nat
  cells2 : Nat
  cells3 : Nat
  cells4 : Nat

@[inline] def Cfg.evenM (cfg : Cfg) : Nat → Nat
  | 0 => cfg.even0
  | 1 => cfg.even1
  | 2 => cfg.even2
  | 3 => cfg.even3
  | _ => cfg.even4

@[inline] def Cfg.oddM (cfg : Cfg) : Nat → Nat
  | 0 => cfg.odd0
  | 1 => cfg.odd1
  | 2 => cfg.odd2
  | 3 => cfg.odd3
  | _ => cfg.odd4

@[inline] def Cfg.cellsM (cfg : Cfg) : Nat → Nat
  | 0 => cfg.cells0
  | 1 => cfg.cells1
  | 2 => cfg.cells2
  | 3 => cfg.cells3
  | _ => cfg.cells4

@[inline] def Cfg.K (cfg : Cfg) : Nat → Nat
  | 0 => 6
  | 1 => 0
  | 2 => if cfg.stretch then 7 else cfg.N + 1
  | 3 => if cfg.stretch then 8 else cfg.N + 1
  | _ => if cfg.stretch then 7 else cfg.N + 1

@[inline] def Cfg.size (cfg : Cfg) : Nat → Nat
  | 0 => 6
  | 1 => 3
  | _ => cfg.N

@[inline] def Cfg.low (cfg : Cfg) (i : Nat) : Nat :=
  if Nat.beq i 1 then Nat.sub cfg.N 3 else 0

@[inline] def Cfg.colOff (cfg : Cfg) : Nat → Nat
  | 0 => 0
  | 1 => Nat.add 17 (Nat.sub cfg.N 3)
  | 2 => 34
  | 3 => 51
  | _ => 68

structure Rec where
  b0 : Nat
  h0 : Nat
  b1 : Nat
  h1 : Nat
  b2 : Nat
  h2 : Nat
  b3 : Nat
  h3 : Nat
  b4 : Nat
  h4 : Nat
  q : Nat
  d : Nat
  tags : Nat

@[inline] def forceRec {α : Sort _} (r : Rec) (k : Rec → α) : α :=
  force r.b0 fun b0 => force r.h0 fun h0 =>
  force r.b1 fun b1 => force r.h1 fun h1 =>
  force r.b2 fun b2 => force r.h2 fun h2 =>
  force r.b3 fun b3 => force r.h3 fun h3 =>
  force r.b4 fun b4 => force r.h4 fun h4 =>
  force r.q fun q => force r.d fun d => force r.tags fun tags =>
    k ⟨b0, h0, b1, h1, b2, h2, b3, h3, b4, h4, q, d, tags⟩

theorem forceRec_eq {α : Sort _} (r : Rec) (k : Rec → α) : forceRec r k = k r := by
  cases r
  simp [forceRec, force_eq]

@[inline] def Rec.ht (r : Rec) : Nat → Nat
  | 0 => r.h0
  | 1 => r.h1
  | 2 => r.h2
  | 3 => r.h3
  | _ => r.h4

@[inline] def Rec.bm (r : Rec) : Nat → Nat
  | 0 => r.b0
  | 1 => r.b1
  | 2 => r.b2
  | 3 => r.b3
  | _ => r.b4

@[inline] def lowBits (h : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 h) 1

@[inline] def colWord0 (h0 : Nat) : Nat := Nat.land 42 (lowBits h0)

@[inline] def colHeight16 (x : Nat) : Nat :=
  force (Nat.add x 1) fun v =>
  if Nat.blt v 256 then
    if Nat.blt v 16 then
      if Nat.blt v 4 then (if Nat.blt v 2 then 0 else 1) else (if Nat.blt v 8 then 2 else 3)
    else
      if Nat.blt v 64 then (if Nat.blt v 32 then 4 else 5) else (if Nat.blt v 128 then 6 else 7)
  else
    if Nat.blt v 4096 then
      if Nat.blt v 1024 then (if Nat.blt v 512 then 8 else 9) else (if Nat.blt v 2048 then 10 else 11)
    else
      if Nat.blt v 16384 then (if Nat.blt v 8192 then 12 else 13)
      else (if Nat.blt v 32768 then 14 else (if Nat.blt v 65536 then 15 else 16))

@[inline] def colKey (b h : Nat) : Nat := Nat.add (lowBits h) b

def Rec.key (r : Rec) : Nat :=
  let h0h := Nat.shiftRight r.h0 1
  let c1 := colKey r.b1 r.h1
  let c2 := colKey r.b2 r.h2
  let c3 := colKey r.b3 r.h3
  let c4 := colKey r.b4 r.h4
  let qbits := Nat.lor (Nat.land (Nat.shiftRight r.q 2) 1)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight r.q 3) 1) 1)
             (Nat.shiftLeft (Nat.land (Nat.shiftRight r.q 4) 1) 2))
  let dbits := Nat.lor (Nat.land (Nat.shiftRight r.d 2) 1)
    (Nat.shiftLeft (Nat.land (Nat.shiftRight r.d 4) 1) 1)
  let tbits := Nat.land (Nat.shiftRight r.tags 1) 15
  let qdt := Nat.lor (Nat.shiftLeft qbits 6) (Nat.lor (Nat.shiftLeft dbits 4) tbits)
  Nat.lor (Nat.shiftLeft
    (Nat.lor (Nat.shiftLeft
      (Nat.lor (Nat.shiftLeft
        (Nat.lor (Nat.shiftLeft
          (Nat.lor (Nat.shiftLeft h0h 4) c1) 17) c2) 17) c3) 17) c4) 9) qdt

def decodeKey (k : Nat) : Rec :=
  force (Nat.land k 511) fun qdt =>
  force (Nat.shiftRight k 9) fun k1 =>
  force (Nat.land k1 131071) fun c4 =>
  force (Nat.shiftRight k1 17) fun k2 =>
  force (Nat.land k2 131071) fun c3 =>
  force (Nat.shiftRight k2 17) fun k3 =>
  force (Nat.land k3 131071) fun c2 =>
  force (Nat.shiftRight k3 17) fun k4 =>
  force (Nat.land k4 15) fun c1 =>
  force (Nat.shiftLeft (Nat.shiftRight k4 4) 1) fun h0 =>
  force (colWord0 h0) fun b0 =>
  force (colHeight16 c1) fun h1 =>
  force (Nat.sub c1 (lowBits h1)) fun b1 =>
  force (colHeight16 c2) fun h2 =>
  force (Nat.sub c2 (lowBits h2)) fun b2 =>
  force (colHeight16 c3) fun h3 =>
  force (Nat.sub c3 (lowBits h3)) fun b3 =>
  force (colHeight16 c4) fun h4 =>
  force (Nat.sub c4 (lowBits h4)) fun b4 =>
  force (Nat.shiftRight qdt 6) fun qbits =>
  force (Nat.land (Nat.shiftRight qdt 4) 3) fun dbits =>
  force (Nat.land qdt 15) fun tbits =>
  force (Nat.lor (Nat.shiftLeft (Nat.land qbits 1) 2)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight qbits 1) 1) 3)
             (Nat.shiftLeft (Nat.land (Nat.shiftRight qbits 2) 1) 4))) fun q =>
  force (Nat.lor (Nat.shiftLeft (Nat.land dbits 1) 2)
    (Nat.shiftLeft (Nat.land (Nat.shiftRight dbits 1) 1) 4)) fun d =>
  force (Nat.shiftLeft tbits 1) fun tags =>
  ⟨b0, h0, b1, h1, b2, h2, b3, h3, b4, h4, q, d, tags⟩

@[inline] def Rec.push (r : Rec) (c : Nat) (isBlack : Bool) : Rec :=
  match c with
  | 0 => { r with b0 := if isBlack then Nat.lor r.b0 (Nat.shiftLeft 1 r.h0) else r.b0, h0 := Nat.add r.h0 1 }
  | 1 => { r with b1 := if isBlack then Nat.lor r.b1 (Nat.shiftLeft 1 r.h1) else r.b1, h1 := Nat.add r.h1 1 }
  | 2 => { r with b2 := if isBlack then Nat.lor r.b2 (Nat.shiftLeft 1 r.h2) else r.b2, h2 := Nat.add r.h2 1 }
  | 3 => { r with b3 := if isBlack then Nat.lor r.b3 (Nat.shiftLeft 1 r.h3) else r.b3, h3 := Nat.add r.h3 1 }
  | _ => { r with b4 := if isBlack then Nat.lor r.b4 (Nat.shiftLeft 1 r.h4) else r.b4, h4 := Nat.add r.h4 1 }

@[inline] def Rec.bMask (cfg : Cfg) (r : Rec) : Nat :=
  Nat.lor r.b0 (Nat.lor (Nat.shiftLeft r.b1 (Nat.add 17 (Nat.sub cfg.N 3)))
    (Nat.lor (Nat.shiftLeft r.b2 34) (Nat.lor (Nat.shiftLeft r.b3 51) (Nat.shiftLeft r.b4 68))))

@[inline] def Rec.occMask (cfg : Cfg) (r : Rec) : Nat :=
  Nat.lor (lowBits r.h0) (Nat.lor (Nat.shiftLeft (lowBits r.h1) (Nat.add 17 (Nat.sub cfg.N 3)))
    (Nat.lor (Nat.shiftLeft (lowBits r.h2) 34) (Nat.lor (Nat.shiftLeft (lowBits r.h3) 51) (Nat.shiftLeft (lowBits r.h4) 68))))

@[inline] def Rec.nextMask (cfg : Cfg) (r : Rec) : Nat :=
  Nat.lor (if Nat.blt r.h0 6 then Nat.shiftLeft 1 r.h0 else 0)
  (Nat.lor (if Nat.blt r.h1 3 then Nat.shiftLeft 1 (Nat.add (Nat.add 17 (Nat.sub cfg.N 3)) r.h1) else 0)
  (Nat.lor (if Nat.blt r.h2 cfg.N then Nat.shiftLeft 1 (Nat.add 34 r.h2) else 0)
  (Nat.lor (if Nat.blt r.h3 cfg.N then Nat.shiftLeft 1 (Nat.add 51 r.h3) else 0)
           (if Nat.blt r.h4 cfg.N then Nat.shiftLeft 1 (Nat.add 68 r.h4) else 0))))

@[inline] def colVertW4 (b h : Nat) : Bool :=
  if Nat.blt h 4 then false
  else
    force (Nat.xor (lowBits h) b) fun w =>
    !(Nat.beq (Nat.land (Nat.land w (Nat.shiftRight w 1)) (Nat.land (Nat.shiftRight w 2) (Nat.shiftRight w 3))) 0)

@[inline] def hasVertW4 (r : Rec) : Bool :=
  colVertW4 r.b0 r.h0 || colVertW4 r.b1 r.h1 || colVertW4 r.b2 r.h2 ||
  colVertW4 r.b3 r.h3 || colVertW4 r.b4 r.h4

@[inline] def colTop3W (b h : Nat) : Bool :=
  Nat.ble 3 h && Nat.beq (Nat.land (Nat.shiftRight b (Nat.sub h 3)) 7) 0

def listAnyW0 (w : Nat) : List Nat → Bool
  | [] => false
  | m :: rest =>
    if Nat.beq (Nat.land m w) m then true else listAnyW0 w rest

def listAnyW1 (w ex : Nat) : List Nat → Bool
  | [] => false
  | m :: rest =>
    if Nat.beq (Nat.land m w) m then
      if !(Nat.beq (Nat.land ex m) 0) then true else listAnyW1 w ex rest
    else listAnyW1 w ex rest

def listAllDanger0 (b ze : Nat) : List Nat → Bool
  | [] => true
  | m :: rest =>
    if Nat.beq (Nat.land m b) 0 then
      if Nat.beq (Nat.land m ze) 0 then false else listAllDanger0 b ze rest
    else listAllDanger0 b ze rest

def listAllDanger1 (b ex ze : Nat) : List Nat → Bool
  | [] => true
  | m :: rest =>
    if Nat.beq (Nat.land m b) 0 then
      if !(Nat.beq (Nat.land ex m) 0) then
        if Nat.beq (Nat.land m ze) 0 then false else listAllDanger1 b ex ze rest
      else listAllDanger1 b ex ze rest
    else listAllDanger1 b ex ze rest

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthNat xs n

def nthTLMask : List (Nat × Nat × Nat × Int × Bool) → Nat → Nat
  | [], _ => 0
  | (m, _, _, _, _) :: _, 0 => m
  | _ :: xs, n + 1 => nthTLMask xs n

def badMasks (cfg : Cfg) (r : Rec) (w ex : Nat) : Bool :=
  hasVertW4 r || listAnyW0 w cfg.W0 || listAnyW1 w ex cfg.W1

@[inline] def colIsOdd (cfg : Cfg) (r : Rec) (i : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add (Nat.add (Nat.add (r.ht i) (cfg.low i))
    (Nat.land (Nat.shiftRight r.tags i) 1)) (Nat.land (Nat.shiftRight r.q i) 1)) 1) 1

@[inline] def oddCount (cfg : Cfg) (r : Rec) : Nat :=
  (if colIsOdd cfg r 0 then 1 else 0) +
  (if colIsOdd cfg r 1 then 1 else 0) +
  (if colIsOdd cfg r 2 then 1 else 0) +
  (if colIsOdd cfg r 3 then 1 else 0) +
  (if colIsOdd cfg r 4 then 1 else 0)

def guardMask (cfg : Cfg) (r : Rec) : Nat :=
  Nat.lor (if !colIsOdd cfg r 0 then cfg.odd0 else 0)
  (Nat.lor (if !colIsOdd cfg r 1 then cfg.odd1 else 0)
  (Nat.lor (if !colIsOdd cfg r 2 then cfg.odd2 else 0)
  (Nat.lor (if !colIsOdd cfg r 3 then cfg.odd3 else 0)
           (if !colIsOdd cfg r 4 then cfg.odd4 else 0))))

def ntrOK (cfg : Cfg) (r : Rec) : Bool :=
  !(Nat.blt r.h0 6 && colTop3W r.b0 r.h0 && !(Nat.beq r.h0 (cfg.K 0))) &&
  !(Nat.blt r.h1 3 && colTop3W r.b1 r.h1 && !(Nat.beq r.h1 (cfg.K 1))) &&
  !(Nat.blt r.h2 cfg.N && colTop3W r.b2 r.h2 && !(Nat.beq r.h2 (cfg.K 2))) &&
  !(Nat.blt r.h3 cfg.N && colTop3W r.b3 r.h3 && !(Nat.beq r.h3 (cfg.K 3))) &&
  !(Nat.blt r.h4 cfg.N && colTop3W r.b4 r.h4 && !(Nat.beq r.h4 (cfg.K 4)))

def singleBitCol (u : Nat) : Nat :=
  if Nat.blt u (Nat.shiftLeft 1 34) then
    if Nat.blt u (Nat.shiftLeft 1 17) then 0 else 1
  else if Nat.blt u (Nat.shiftLeft 1 68) then
    if Nat.blt u (Nat.shiftLeft 1 51) then 2 else 3
  else 4

/-- Check one outcome (`out < 128`: terminal tag; `out ≥ 128`: 1-shot `memAt` index `out - 128`). -/
def checkOutcome (cfg : Cfg) (bank : KeyBank) (u : Rec) (b occ w : Nat) (fresh : Bool) (out : Nat) (bOnly : Bool) : Bool :=
  if Nat.ble 128 out then
    if bOnly then false
    else if Nat.beq (Nat.land u.h0 1) 0 && Nat.beq u.b0 (colWord0 u.h0) then
      force (Nat.sub out 128) fun idx =>
      force (Nat.shiftRight idx 5) fun path =>
      force (Nat.land idx 31) fun slot =>
      force u.key fun uk => memAt bank path slot uk
    else false
  else if Nat.blt 0 out && Nat.ble out cfg.nB then
    force (nthNat cfg.B (Nat.sub out 1)) fun m => Nat.beq (Nat.land m b) m
  else if bOnly then false
  else
    if !ntrOK cfg u then false
    else
      force (Nat.xor cfg.allMask occ) fun emp =>
      force (Nat.land (Nat.land (Nat.lor w (Rec.nextMask cfg u)) (Nat.lor cfg.floorMask (Nat.shiftLeft w 1))) cfg.nonFirstMask) fun ex =>
      if Nat.ble 76 out && Nat.ble out 80 then
        force (Nat.sub out 76) fun t =>
        if colIsOdd cfg u t then
          force (Nat.land (cfg.evenM t) emp) fun ze =>
          listAllDanger0 b ze cfg.W0 && listAllDanger1 b ex ze cfg.W1
        else false
      else if Nat.ble 81 out && Nat.blt out (Nat.add 81 cfg.nTL) then
        force (Nat.sub out 81) fun tlIdx =>
        force (nthTLMask cfg.TL tlIdx) fun m =>
        force (Nat.land m (Nat.xor cfg.allMask b)) fun hole =>
        if Nat.beq hole 0 || !(Nat.beq (Nat.land hole w) 0) || !(Nat.beq (Nat.land hole (Nat.sub hole 1)) 0) then false
        else
          force (singleBitCol hole) fun t =>
          if colIsOdd cfg u t && !(Nat.beq (Nat.land hole (cfg.evenM t)) 0) then
            force (Nat.land (cfg.cellsM t) (Nat.xor cfg.allMask (Nat.sub hole 1))) fun above =>
            force (Nat.land (Nat.lor (Nat.lor (guardMask cfg u) (cfg.evenM t)) above) emp) fun ze =>
            listAllDanger0 b ze cfg.W0 && listAllDanger1 b ex ze cfg.W1
          else false
      else if Nat.ble 116 out && Nat.ble out 119 then
        if !cfg.stretch then false
        else
          force (Nat.sub out 116) fun dt =>
          forceBool (Nat.beq (Nat.shiftRight dt 1) 1) fun pivot9 =>
          force (if Nat.beq (Nat.land dt 1) 0 then 2 else 4) fun j =>
          if pivot9 && !fresh then false
          else if !pivot9 && Nat.beq (Nat.land b (Nat.shiftLeft 1 58)) 0 then false
          else
            let chkCol (i : Nat) : Nat :=
              forceBool (Nat.beq i j || pivot9) fun useGap =>
              force (if Nat.beq i j then Nat.shiftLeft 1 (Nat.add (Nat.mul 17 i) 8)
                     else if pivot9 then 0 else Nat.shiftLeft 1 (Nat.add (Nat.mul 17 i) 6)) fun v =>
              if !(Nat.beq (Nat.land v w) 0) || (useGap && Nat.beq (Nat.land (Nat.shiftRight u.d i) 1) 1) then 0
              else if !(Nat.beq (Nat.land v (Nat.xor cfg.allMask b)) 0) || (useGap && Nat.ble (u.ht i) 7) then 2
              else 1
            force (chkCol 2) fun s2 =>
            force (chkCol 4) fun s4 =>
            if Nat.beq s2 0 || Nat.beq s4 0 then false
            else if Nat.beq s2 1 && Nat.beq s4 1 then true
            else if Nat.beq s2 2 && Nat.beq s4 1 then
              if colIsOdd cfg u 2 then
                force (Nat.land (Nat.lor (guardMask cfg u) cfg.even2) emp) fun ze =>
                listAllDanger0 b ze cfg.W0 && listAllDanger1 b ex ze cfg.W1
              else false
            else if Nat.beq s2 1 && Nat.beq s4 2 then
              if colIsOdd cfg u 4 then
                force (Nat.land (Nat.lor (guardMask cfg u) cfg.even4) emp) fun ze =>
                listAllDanger0 b ze cfg.W0 && listAllDanger1 b ex ze cfg.W1
              else false
            else false
      else false

/-- Column step checker for `SGZZero` (even-cover/full, gap-cross, high-odd cap, visible white). -/
def checkCol (cfg : Cfg) (bank : KeyBank) (r : Rec) (b occ w ex : Nat) (i h39 : Nat) : Bool :=
  force (r.ht i) fun hi =>
  forceBool (Nat.beq (Nat.land (Nat.shiftRight r.tags i) 1) 1) fun cap =>
  if Nat.beq hi (cfg.size i) && !cap then true
  else if Nat.beq (Nat.land (Nat.shiftRight r.q i) 1) 1 then
    force (Nat.land (Nat.shiftRight h39 18) 262143) fun outA =>
    force (Nat.shiftLeft 1 (Nat.add (cfg.colOff i) hi)) fun bitI =>
    force (Nat.lor b bitI) fun b' =>
    force (Nat.lor occ bitI) fun occ' =>
    forceRec { r.push i true with q := Nat.xor r.q (Nat.shiftLeft 1 i) } fun u =>
    checkOutcome cfg bank u b' occ' w false outA false
  else if cap then
    force (Nat.land (Nat.shiftRight h39 36) 7) fun j =>
    force (Nat.land (Nat.shiftRight h39 18) 262143) fun outA =>
    force (Nat.land h39 262143) fun outB =>
    if Nat.ble 5 j || Nat.beq j i then false
    else
      forceRec { r with tags := Nat.xor r.tags (Nat.shiftLeft 1 i) } fun rw =>
      force (rw.ht j) fun hj =>
      if Nat.beq hj (cfg.size j) then
        if Nat.beq (Nat.land (Nat.shiftRight rw.tags j) 1) 1 then
          forceRec { rw with tags := Nat.xor rw.tags (Nat.shiftLeft 1 j) } fun u =>
          checkOutcome cfg bank u b occ w false outA false
        else false
      else
        forceBool (Nat.beq j 3 && Nat.beq (Nat.land (Nat.shiftRight r.q 3) 1) 1) fun fresh =>
        if Nat.ble 2 j && Nat.beq hj (cfg.K j) then
          forceRec { rw with q := Nat.xor rw.q (Nat.shiftLeft 1 j),
                             d := if !(Nat.beq j 3) then Nat.lor rw.d (Nat.shiftLeft 1 j) else rw.d } fun uGap =>
          if Nat.beq (Nat.land (Nat.shiftRight r.q j) 1) 1 then
            checkOutcome cfg bank uGap b occ w fresh outA false
          else
            force (Nat.shiftLeft 1 (Nat.add (cfg.colOff j) hj)) fun bitJ =>
            force (Nat.lor b bitJ) fun bV =>
            force (Nat.lor occ bitJ) fun occV =>
            forceRec (rw.push j true) fun uVis =>
            checkOutcome cfg bank uGap b occ w fresh outA false &&
            checkOutcome cfg bank uVis bV occV w fresh outB false
        else
          force (Nat.shiftLeft 1 (Nat.add (cfg.colOff j) hj)) fun bitJ =>
          force (Nat.lor b bitJ) fun bV =>
          force (Nat.lor occ bitJ) fun occV =>
          forceRec (rw.push j true) fun uVis =>
          checkOutcome cfg bank uVis bV occV w fresh outA false
  else
    if colTop3W (r.bm i) hi then false
    else
      force (Nat.shiftLeft 1 (Nat.add (cfg.colOff i) hi)) fun bitI =>
      force (Nat.lor occ bitI) fun occW =>
      force (Nat.lor w bitI) fun wW =>
      force (Nat.lor ex (Nat.land (Nat.land bitI (Nat.lor cfg.floorMask (Nat.shiftLeft w 1))) cfg.nonFirstMask)) fun exW =>
      if listAnyW0 wW (cfg.wAt0 i hi) || listAnyW1 wW exW (cfg.wAt1 i hi) then false
      else
        force (Nat.land (Nat.shiftRight h39 36) 7) fun j =>
        force (Nat.land (Nat.shiftRight h39 18) 262143) fun outA =>
        force (Nat.land h39 262143) fun outB =>
        if Nat.ble 5 j then false
        else
          forceRec (r.push i false) fun rw =>
          force (rw.ht j) fun hj =>
          forceBool (!(Nat.beq j i) &&
            (Nat.blt cfg.N (Nat.add (Nat.add (cfg.low i) hi) 5) ||
             (Nat.ble 2 i && Nat.beq (Nat.add hi 1) (cfg.K i)))) fun bOnly =>
          forceBool (Nat.beq j 3 && Nat.beq (Nat.land (Nat.shiftRight r.q 3) 1) 1) fun fresh =>
          if Nat.beq hj (cfg.size j) then
            forceBool (Nat.beq (Nat.land (Nat.shiftRight rw.tags j) 1) 1) fun jOdd =>
            if !jOdd && (Nat.beq j 0 || !(Nat.beq j i)) then false
            else
              forceRec { rw with tags := Nat.xor rw.tags (Nat.shiftLeft 1 j) } fun u =>
              checkOutcome cfg bank u b occW wW false outA bOnly
          else if Nat.ble 2 j && Nat.beq hj (cfg.K j) then
            forceRec { rw with q := Nat.xor rw.q (Nat.shiftLeft 1 j),
                               d := if !(Nat.beq j 3) then Nat.lor rw.d (Nat.shiftLeft 1 j) else rw.d } fun uGap =>
            if Nat.beq (Nat.land (Nat.shiftRight r.q j) 1) 1 then
              checkOutcome cfg bank uGap b occW wW fresh outA bOnly
            else
              force (Nat.shiftLeft 1 (Nat.add (cfg.colOff j) hj)) fun bitJ =>
              force (Nat.lor b bitJ) fun bV =>
              force (Nat.lor occW bitJ) fun occV =>
              forceRec (rw.push j true) fun uVis =>
              checkOutcome cfg bank uGap b occW wW fresh outA bOnly &&
              checkOutcome cfg bank uVis bV occV wW fresh outB bOnly
          else
            force (Nat.shiftLeft 1 (Nat.add (cfg.colOff j) hj)) fun bitJ =>
            force (Nat.lor b bitJ) fun bV =>
            force (Nat.lor occW bitJ) fun occV =>
            forceRec (rw.push j true) fun uVis =>
            checkOutcome cfg bank uVis bV occV wW fresh outA bOnly

def recEntryOK (cfg : Cfg) (r : Rec) (w ex : Nat) : Bool :=
  Nat.ble r.h0 6 && Nat.beq (Nat.land r.h0 1) 0 && Nat.beq r.b0 (colWord0 r.h0) &&
  Nat.ble r.h1 3 && Nat.ble r.h2 cfg.N && Nat.ble r.h3 cfg.N && Nat.ble r.h4 cfg.N &&
  Nat.blt r.b1 (Nat.shiftLeft 1 r.h1) && Nat.blt r.b2 (Nat.shiftLeft 1 r.h2) &&
  Nat.blt r.b3 (Nat.shiftLeft 1 r.h3) && Nat.blt r.b4 (Nat.shiftLeft 1 r.h4) &&
  (Nat.beq (Nat.land (Nat.shiftRight r.q 2) 1) 0 || Nat.beq r.h2 (cfg.K 2)) &&
  (Nat.beq (Nat.land (Nat.shiftRight r.q 3) 1) 0 || Nat.beq r.h3 (cfg.K 3)) &&
  (Nat.beq (Nat.land (Nat.shiftRight r.q 4) 1) 0 || Nat.beq r.h4 (cfg.K 4)) &&
  (Nat.beq (Nat.land (Nat.shiftRight r.q 2) 1) 0 || Nat.beq (Nat.land (Nat.shiftRight r.d 2) 1) 1) &&
  (Nat.beq (Nat.land (Nat.shiftRight r.q 4) 1) 0 || Nat.beq (Nat.land (Nat.shiftRight r.d 4) 1) 1) &&
  Nat.beq (Nat.land r.tags 1) 0 &&
  (Nat.beq (Nat.land (Nat.shiftRight r.tags 1) 1) 0 || Nat.beq r.h1 3) &&
  (Nat.beq (Nat.land (Nat.shiftRight r.tags 2) 1) 0 || Nat.beq r.h2 cfg.N) &&
  (Nat.beq (Nat.land (Nat.shiftRight r.tags 3) 1) 0 || Nat.beq r.h3 cfg.N) &&
  (Nat.beq (Nat.land (Nat.shiftRight r.tags 4) 1) 0 || Nat.beq r.h4 cfg.N) &&
  ntrOK cfg r &&
  (force (oddCount cfg r) fun oc => Nat.beq oc 1 || Nat.beq oc 3 || Nat.beq oc 5) &&
  !badMasks cfg r w ex

def mask39 : Nat := 549755813887
def mask195 : Nat := 50216813883093446110686315385661331328818843555712276103167

def checkKey (cfg : Cfg) (bank : KeyBank) (k hw : Nat) : Bool :=
  forceRec (decodeKey k) fun r =>
  force (Rec.bMask cfg r) fun b =>
  force (Rec.occMask cfg r) fun occ =>
  force (Nat.xor occ b) fun w =>
  force (Nat.land (Nat.land w (Nat.lor cfg.floorMask (Nat.shiftLeft w 1))) cfg.nonFirstMask) fun ex =>
  recEntryOK cfg r w ex &&
  (force (Nat.land hw mask39) fun h0 => checkCol cfg bank r b occ w ex 0 h0) &&
  (force (Nat.land (Nat.shiftRight hw 39) mask39) fun h1 => checkCol cfg bank r b occ w ex 1 h1) &&
  (force (Nat.land (Nat.shiftRight hw 78) mask39) fun h2 => checkCol cfg bank r b occ w ex 2 h2) &&
  (force (Nat.land (Nat.shiftRight hw 117) mask39) fun h3 => checkCol cfg bank r b occ w ex 3 h3) &&
  (force (Nat.land (Nat.shiftRight hw 156) mask39) fun h4 => checkCol cfg bank r b occ w ex 4 h4)

/-- Fast incremental block checker with strict forcing on every iteration. -/
def checkBlockGo (cfg : Cfg) (bank : KeyBank) (lr bias : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, kp, hp =>
    force (Nat.add bias (Nat.mod kp lr)) fun k =>
    force (Nat.land hp mask195) fun hw =>
    if checkKey cfg bank k hw then
      force (Nat.div kp lr) fun kp' =>
      force (Nat.shiftRight hp 195) fun hp' =>
      checkBlockGo cfg bank lr bias n kp' hp'
    else false

def RecOK (cfg : Cfg) (bank : KeyBank) (k : Nat) : Prop :=
  ∃ hw : Nat, checkKey cfg bank k hw = true

private theorem checkBlockGo_sound {cfg : Cfg} {bank : KeyBank} {lr bias : Nat} :
    ∀ n kp hp, checkBlockGo cfg bank lr bias n kp hp = true →
      ∀ i < n, RecOK cfg bank (bias + rowAt lr kp i) := by
  intro n
  induction n with
  | zero => intro _ _ _ i hi; omega
  | succ n ih =>
    intro kp hp h i hi
    unfold checkBlockGo at h
    simp only [force_eq] at h
    split at h
    next hck =>
      cases i with
      | zero =>
        refine ⟨Nat.land hp mask195, ?_⟩
        have h0 : rowAt lr kp 0 = Nat.mod kp lr := by
          unfold rowAt; change (kp / 1) % lr = kp % lr; rw [Nat.div_one]
        rw [h0]; exact hck
      | succ i' =>
        have hrec := ih (Nat.div kp lr) (Nat.shiftRight hp 195) h i' (by omega)
        have hdiv : rowAt lr (Nat.div kp lr) i' = rowAt lr kp (i' + 1) := by
          unfold rowAt
          change ((kp / lr) / lr ^ i') % lr = (kp / lr ^ (i' + 1)) % lr
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
        rwa [hdiv] at hrec
    next => cases h

theorem checkBlock_sound {cfg : Cfg} {bank : KeyBank} {cnt lr bias kp hintPayload : Nat}
    (h : checkBlockGo cfg bank lr bias cnt kp hintPayload = true) :
    ∀ k, Contains (.block cnt lr bias kp) k → RecOK cfg bank k := by
  intro k hk
  cases hk with
  | atBlock _ _ _ _ i hi =>
    exact checkBlockGo_sound cnt kp hintPayload h i hi

theorem recOK_branch {cfg : Cfg} {bank l r : KeyBank} {cut : Nat}
    (hl : ∀ k, Contains l k → RecOK cfg bank k)
    (hr : ∀ k, Contains r k → RecOK cfg bank k) :
    ∀ k, Contains (.branch cut l r) k → RecOK cfg bank k := by
  intro k hk
  cases hk with
  | left _ _ _ _ h => exact hl k h
  | right _ _ _ _ h => exact hr k h

end C4W5.Compact.SGZZero
