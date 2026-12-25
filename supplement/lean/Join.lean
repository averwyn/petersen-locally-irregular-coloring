import Grid
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace GP.Shape

def Bounds (s : Shape) : Prop := 0 ≤ s.R ∧ -s.R ≤ s.p ∧ s.p ≤ s.R ∧ -s.R ≤ s.q ∧ s.q ≤ s.R

theorem local_copy {s : Shape} (hs : s.Bounds) {i a : Int} {f g : Grid}
    (he : ∀ z j, i-s.R ≤ z → z ≤ i+s.R → f z j = g (z-a) j)
    (hg : ∀ z j, s.loc g z j=true) (j : Int) :
    s.loc f i j=true := by
  unfold Bounds at hs
  unfold loc
  rw [he (i-s.p) j (by omega) (by omega),he (i+s.p) j (by omega) (by omega),
      he (i-s.q) _ (by omega) (by omega),he (i+s.q) _ (by omega) (by omega),he i _ (by omega) (by omega)]
  rw [show i-s.p-a=i-a-s.p by omega,show i+s.p-a=i-a+s.p by omega,
      show i-s.q-a=i-a-s.q by omega,show i+s.q-a=i-a+s.q by omega]
  exact hg _ _

/-- Insert any nonnegative number of copies of D before U. Split by the
first column of the window, so even a window meeting both seams is covered. -/
theorem insert {s : Shape} {P U : Grid} {H D : Int}
    (hs : s.Bounds) (hD : 0<D) (hH : 2*s.R<H)
    (p : s.Ready D 0 P) (u : s.Ready H 1 U)
    (pref : ∀ i j, 0≤i → i<2*s.R → U i j=P i j)
    (m : Int) (hm : 0 ≤ m) :
    Paint (s.w*(m*D+H)) s.p (s.q+s.r*(m*D+H)) := by
  let B := m*D
  have hB : 0 ≤ B := Int.mul_nonneg hm (Int.le_of_lt hD)
  have hr := hs.1
  let F : Grid := fun i j => if i<B then P i j else U (i-B) j
  let g := wind (B+H) 1 F
  have sh : Shift (B+H) 1 g := wind_shift _ (by omega) _
  have vp : VPer s.w g := by
    apply wind_v
    intro i j
    simp only [F,p.2.1 i j,u.2.1 (i-B) j]
  have base (i j : Int) (l : 0 ≤ i) (r : i<B+H) : g i j=F i j :=
    wind_in F l r 1 j
  have first (i j : Int) (l : 0≤i) (r : i<B+2*s.R) : g i j=P i j := by
    rw [base _ _ l (by omega)]
    unfold F
    split
    · rfl
    rw [pref _ _ (by omega) (by omega)]
    have h := p.1.mul (i-B) j m
    rw [show i-B+m*D=i by unfold B;omega, Int.mul_zero,Int.add_zero] at h
    exact h.symm
  have later (i j : Int) (l : B≤i) (r : i<B+H+2*s.R) : g i j=U (i-B) j := by
    by_cases hh : i<B+H
    · rw [base _ _ (by omega) hh]
      simp only [F,ite_eq_right (show ¬ i<B by omega)]
    let z := i-(B+H)
    have h1 : 0≤z := by unfold z;omega
    have h2 : z<2*s.R := by unfold z;omega
    calc
      g i j = g (z+(B+H)) j := by congr 1;unfold z;omega
      _ = g z (j+1) := sh _ _
      _ = P z (j+1) := first _ _ h1 (by omega)
      _ = U z (j+1) := (pref _ _ h1 h2).symm
      _ = U (z+H) j := (u.1 z j).symm
      _ = U (i-B) j := by congr 1;unfold z;omega
  apply Ready.paint (s:=s) (f:=g)
  apply fromBand s (B:=s.R) (by omega) sh vp
  intro i j l r
  by_cases side : i-s.R < B
  · apply local_copy hs (a:=0) _ p.2.2
    intro z k zl zr
    rw [Int.sub_zero]
    exact first _ _ (by omega) (by omega)
  · apply local_copy hs (a:=B) _ u.2.2
    intro z k zl zr
    exact later _ _ (by omega) (by omega)

end GP.Shape
