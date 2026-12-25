import Base
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace GP

/-- The three edge types, each indexed by the starting column.
The rung joins the two vertices in that column. -/
inductive Edge (n : Nat) where
  | outer : Fin n → Edge n
  | inner : Fin n → Edge n
  | rung : Fin n → Edge n
  deriving DecidableEq

variable {n : Nat} (hn : 0 < n)

def col (i : Int) : Fin n :=
  ⟨(i%n).toNat,by
    have h := Int.emod_lt_of_pos i (show 0<(n:Int) by omega)
    omega⟩

theorem valCol (i : Int) : ((col hn i).val:Int) = i%n := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem colStep (i : Int) : col hn (i+n) = col hn i := by
  apply Fin.ext
  change ((i+n)%(n:Int)).toNat=(i%(n:Int)).toNat
  rw [Int.add_emod_right]

def count3 {α : Type} [DecidableEq α] (e a b c : α) :=
  (decide (a=e)).toNat + (decide (b=e)).toNat + (decide (c=e)).toNat

/-- Degrees in the subgraph of the chosen colour. -/
def outerDeg {α : Type} [DecidableEq α] (f : Edge n → α) (i : Int) (c : α) :=
  count3 c (f (.outer (col hn (i-1)))) (f (.outer (col hn i))) (f (.rung (col hn i)))
def innerDeg {α : Type} [DecidableEq α] (k : Nat) (f : Edge n → α) (i : Int) (c : α) :=
  count3 c (f (.inner (col hn (i-k)))) (f (.inner (col hn i))) (f (.rung (col hn i)))

/-- On every edge, compare degrees at its endpoints in that edge's own colour. -/
def LIEC {α : Type} [DecidableEq α] (k : Nat) (f : Edge n → α) : Prop :=
  ∀ i : Int,
    (let c := f (.outer (col hn i)); outerDeg hn f i c ≠ outerDeg hn f (i+1) c) ∧
    (let c := f (.inner (col hn i)); innerDeg hn k f i c ≠ innerDeg hn k f (i+k) c) ∧
    (let c := f (.rung (col hn i)); outerDeg hn f i c ≠ innerDeg hn k f i c)

def Colourable (k m : Nat) := ∃ f : Edge n → Fin m, LIEC hn k f

theorem one_impossible (k : Nat) : ¬Colourable hn k 1 := by
  rintro ⟨f,h⟩
  have he (e : Edge n) : f e=0 := Subsingleton.elim _ _
  have u := (h 0).1
  simp [outerDeg,he] at u

theorem count3_iff (a b c r t s w v z : Bool) :
    ((count3 b a b c ≠ count3 b b r t) ∧
     (count3 w s w c ≠ count3 w w v z) ∧
     (count3 c a b c ≠ count3 c s w c)) ↔
    ((a.toNat+c.toNat != r.toNat+t.toNat) &&
     (s.toNat+c.toNat != v.toNat+z.toNat) &&
     (a.toNat+b.toNat != s.toNat+w.toNat)) = true := by
  revert a b c r t s w v z
  decide +kernel

def readCell (f : Edge n → Bool) (i : Int) : Cell :=
  ⟨f (.outer (col hn i)), f (.inner (col hn i)), f (.rung (col hn i))⟩

theorem bool_iff (k : Nat) (f : Edge n → Bool) : LIEC hn k f ↔
    ∀ i, Good (readCell hn f (i-1)) (readCell hn f (i+1))
      (readCell hn f (i-k)) (readCell hn f (i+k)) (readCell hn f i)=true := by
  unfold LIEC
  apply forall_congr'
  intro i
  simp only [outerDeg,innerDeg,Int.add_sub_cancel,Good,readCell]
  exact count3_iff ..

def toBit (x : Fin 2) : Bool := decide (x=1)
def fromBit (x : Bool) : Fin 2 := if x then 1 else 0

theorem inj2 {x y : Fin 2} : toBit x = toBit y ↔ x=y := by
  simp only [toBit,decide_eq_decide]
  omega

theorem bitLIEC (k : Nat) (f : Edge n → Fin 2) :
    LIEC hn k (fun e => toBit (f e)) ↔ LIEC hn k f := by
  simp only [LIEC,outerDeg,innerDeg,count3,inj2]

theorem equivalence (k : Nat) : Paint n 1 k ↔ Colourable hn k 2 := by
  constructor
  · rintro ⟨f,h,hf⟩
    let c : Edge n → Fin 2 := fun
      | .outer i => fromBit (f i.val).a
      | .inner i => fromBit (f i.val).b
      | .rung i => fromBit (f i.val).c
    have inv (t : Bool) : toBit (fromBit t)=t := by cases t <;> rfl
    have e : readCell hn (fun x => toBit (c x)) = f := by
      funext i
      simp only [readCell,c,valCol,h.wrap,inv]
    refine ⟨c,(bitLIEC hn k c).mp ((bool_iff hn k _).mpr ?_)⟩
    rw [e]; exact hf
  · rintro ⟨c,hc⟩
    let g := fun e => toBit (c e)
    refine ⟨readCell hn g,?_,(bool_iff hn k g).mp ((bitLIEC hn k c).mpr hc)⟩
    intro i
    simp [readCell,colStep]

end GP
