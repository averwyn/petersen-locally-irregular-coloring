import Finite
set_option autoImplicit false
namespace GP

def Box (r i j : Int) : Prop := -r ≤ i+j ∧ i+j ≤ r ∧ -r ≤ i-j ∧ i-j ≤ r
instance (r i j : Int) : Decidable (Box r i j) := by unfold Box; infer_instance

theorem box_bound {r i j x y : Int} (e : Box r i j) (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ x) :
    -r*x ≤ i*x+j*y ∧ i*x+j*y ≤ r*x := by
  unfold Box at e
  have a := Int.mul_le_mul_of_nonneg_right e.1 hy
  have b := Int.mul_le_mul_of_nonneg_right e.2.1 hy
  have c := Int.mul_le_mul_of_nonneg_right (show -r ≤ i by omega) (show 0 ≤ x-y by omega)
  have d := Int.mul_le_mul_of_nonneg_right (show i ≤ r by omega) (show 0 ≤ x-y by omega)
  simp only [Int.mul_sub,Int.add_mul,Int.neg_mul] at *
  omega

/-- The cone is given by two nonzero boundary vectors. Equal vectors encode a ray. -/
structure Cone where
  p : Int
  q : Int
  r : Int
  s : Int
def Cone.a (v : Cone) := v.p+v.r
def Cone.b (v : Cone) := v.q+v.s
def Cone.inside (v : Cone) (x y : Int) : Prop :=
  ∃ u w t : Int, 0 < u ∧ 0 < w ∧ 0 < t ∧
     x*t=v.p*u+v.r*w ∧ y*t=v.q*u+v.s*w

def Cone.cert (v : Cone) :=
  decide (0 < v.a ∧ 0 ≤ v.b ∧ v.b ≤ v.a) &&
  scan (-8) 9 (fun i => scan (-8) 9 (fun j =>
    decide (Box 8 i j → i*v.a+j*v.b ≤ 0 → i*v.p+j*v.q ≤ 0 ∧ i*v.r+j*v.s ≤ 0)))

theorem Cone.order {v : Cone} {x y i j : Int} (hv : v.cert=true) (hin : v.inside x y)
    (h : Box 8 i j) (e : i*v.a+j*v.b ≤ 0) : i*x+j*y ≤ 0 := by
  have he := h
  unfold Box at he
  have hh := scan_ok (i := i) (Bool.and_eq_true_iff.mp hv).2 (by omega) (by omega)
  have hq := scan_ok (i := j) hh (by omega) (by omega)
  obtain ⟨f,g⟩ := of_decide_eq_true hq h e
  obtain ⟨u,w,t,hu,hw,ht,hx,hy⟩ := hin
  have f' := Int.mul_le_mul_of_nonneg_right f (Int.le_of_lt hu)
  have g' := Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt hw)
  apply Int.le_of_mul_le_mul_right _ ht
  have fe : (i*x+j*y)*t = (i*v.p+j*v.q)*u+(i*v.r+j*v.s)*w := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, hx,hy]
    grind
  rw [fe,Int.zero_mul]
  simp only [Int.zero_mul] at f' g'
  omega

theorem transfer {v : Cone} {x y : Int} (hv : v.cert=true) (hin : v.inside x y)
    (z : Int) : ∃ w, -4*v.a-1 ≤ w ∧ w < 4*v.a+1 ∧
    ∀ i j, Box 4 i j → (i*x+j*y ≤ z ↔ i*v.a+j*v.b ≤ w) := by
  obtain ⟨ha,hb,hab⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  let P := fun w : Int => w = -4*v.a-1 ∨
    ∃ i j, Box 4 i j ∧ i*x+j*y ≤ z ∧ i*v.a+j*v.b = w
  obtain ⟨w,hw,hl,hu,hm⟩ := peak P (-4*v.a-1) (8*v.a+1).toNat (.inl rfl)
  refine ⟨w,hl,by omega,fun i j he => ?_⟩
  have bnd := box_bound he (Int.le_of_lt ha) hb hab
  constructor
  · intro hi
    exact hm _ (.inr ⟨i,j,he,hi,rfl⟩) (by omega)
  · intro hi
    rcases hw with ew | ⟨a,b,eab,h1,h2⟩
    · omega
    have dd := Cone.order (i:=i-a) (j:=j-b) hv hin (by unfold Box at *; omega) (by
      simp only [Int.sub_mul]; omega)
    simp only [Int.sub_mul] at dd
    omega
end GP
