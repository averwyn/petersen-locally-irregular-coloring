import Finite
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace GP

abbrev Grid := Int → Int → Cell

def Shift {α : Type} (H d : Int) (g : Int → Int → α) : Prop :=
  ∀ i j, g (i+H) j = g i (j+d)

def VPer (w : Int) (g : Grid) := ∀ i, Period w (g i)

def wind (H d : Int) (g : Grid) : Grid :=
  fun i j => g (i%H) (j+(i/H)*d)

theorem wind_shift (g : Grid) {H : Int} (h : 0<H) (d : Int) :
    Shift H d (wind H d g) := by
  intro i j
  unfold wind
  rw [Int.add_emod_right, show (i+H)/H = i/H+1 by
    simpa using Int.add_mul_ediv_right i 1 (show H ≠ 0 by omega)]
  congr 1;grind

theorem wind_v {g : Grid} {w : Int} (h : VPer w g) (H d : Int) : VPer w (wind H d g) := by
  intro i j
  unfold wind
  rw [show j+w+i/H*d=j+i/H*d+w by omega,h _]

theorem wind_in (g : Grid) {i H : Int} (a : 0≤i) (b : i<H) (d j : Int) :
    wind H d g i j = g i j := by
  simp [wind, Int.emod_eq_of_lt a b,Int.ediv_eq_zero_of_lt a b]

theorem Shift.mul {α : Type} {f : Int → Int → α} {H t : Int} (h : Shift H t f) (i j d : Int) :
    f (i+d*H) j = f i (j+d*t) := by
  have aux (a b : Int) (k : Nat) : f (a+(k:Int)*H) b = f a (b+(k:Int)*t) := by
    induction k generalizing b with
    | zero => simp
    | succ k ih =>
      rw [show a+((k+1:Nat):Int)*H=a+k*H+H by push_cast;grind,h,ih]
      congr 1;push_cast;grind
  cases d with
  | ofNat k => exact aux i j k
  | negSucc k =>
    have hn : Int.negSucc k = -((k+1:Nat):Int) := rfl
    have hh := aux (i+Int.negSucc k*H) (j+Int.negSucc k*t) (k+1)
    rw [show i+Int.negSucc k*H + ((k+1:Nat):Int)*H = i by rw [hn];grind,
        show j+Int.negSucc k*t + ((k+1:Nat):Int)*t = j by rw [hn];grind] at hh
    exact hh.symm

theorem Shift.reduce {α : Type} {f : Int → Int → α} {H t : Int} (h : Shift H t f)
    (i j b : Int) :
    f i j = f ((i-b)%H+b) (j+(i-b)/H*t) := by
  rw [← h.mul]
  have h1 := Int.ediv_mul_add_emod (i-b) H
  congr 1; omega

/-- Horizontal offsets p and q, vertical offset r, height w, radius R. -/
structure Shape where
  p : Int
  q : Int
  r : Int
  w : Int
  R : Int

namespace Shape
def loc (s : Shape) (f : Grid) (i j : Int) : Bool :=
  Good (f (i-s.p) j) (f (i+s.p) j) (f (i-s.q) (j-s.r))
    (f (i+s.q) (j+s.r)) (f i j)
def Ready (s : Shape) (H d : Int) (f : Grid) : Prop :=
  Shift H d f ∧ VPer s.w f ∧ ∀ i j, s.loc f i j = true

theorem local_shift (s : Shape) {H d : Int} {f : Grid} (h : Shift H d f) :
    Shift H d (s.loc f) := by
  intro i j
  unfold loc
  rw [show i+H-s.p=i-s.p+H by omega,show i+H+s.p=i+s.p+H by omega,
      show i+H-s.q=i-s.q+H by omega,show i+H+s.q=i+s.q+H by omega]
  simp only [h _ _]
  rw [show j-s.r+d=j+d-s.r by omega,show j+s.r+d=j+d+s.r by omega]

theorem local_v (s : Shape) {f : Grid} (h : VPer s.w f) (i : Int) :
    Period s.w (s.loc f i) := by
  intro j
  unfold loc
  rw [show j+s.w-s.r=j-s.r+s.w by omega,show j+s.w+s.r=j+s.r+s.w by omega]
  simp only [h _ _]

theorem fromBand (s : Shape) {H d B : Int} {f : Grid} (hn : 0<H)
    (h : Shift H d f) (e : VPer s.w f)
    (a : ∀ i j, B≤i → i<B+H → s.loc f i j=true) : s.Ready H d f := by
  refine ⟨h,e,fun i j => ?_⟩
  rw [(s.local_shift h).reduce i j B]
  have hl := Int.emod_nonneg (i-B) (show H≠0 by omega)
  have hu := Int.emod_lt_of_pos (i-B) hn
  exact a _ _ (by omega) (by omega)

theorem Ready.paint {s : Shape} {H : Int} {f : Grid} (g : s.Ready H 1 f) :
    Paint (s.w*H) s.p (s.q+s.r*H) := by
  obtain ⟨a,b,c⟩ := g
  refine ⟨fun i => f i 0,?_,?_⟩
  · intro i
    change f (i+s.w*H) 0=f i 0
    simpa only [Int.mul_one,Int.zero_add,Int.add_zero] using (a.mul i 0 s.w).trans
       (by simpa using b i 0 : f i (0+s.w*1)=f i 0)
  · intro i
    dsimp only
    rw [show i-(s.q+s.r*H)=i-s.q+(-s.r)*H by grind,show i+(s.q+s.r*H)=i+s.q+s.r*H by grind,
        a.mul (i-s.q) 0 (-s.r),a.mul (i+s.q) 0 s.r]
    simpa [loc] using c i 0
end Shape
end GP
