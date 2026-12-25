import Tables
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace GP

def pos (n : Int) (h : Bool) (z : Int) := if h then z+2*n else z
def roll (f : Wall) (n i : Int) : Cell :=
  let r := (i+n)%(4*n)
  if r < 2*n then f false (r-n) else f true (r-3*n)

theorem rolls (f : Wall) (n : Int) : Period (4*n) (roll f n) := by
  intro i
  unfold roll
  rw [show i+4*n+n=i+n+4*n by omega,Int.add_emod_right]

theorem center (n : Int) (f : Wall) (h : Bool) (z : Int)
    (hz : -n ≤ z) (hu : z < n) : roll f n (pos n h z) = f h z := by
  cases h
  · simp only [roll,pos,Bool.false_eq_true,ite_false]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp [ite_eq_left (show z+n<2*n by omega)]
  · simp only [roll,pos,ite_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega),ite_eq_right (by omega)]
    rw [show z+2*n+n-3*n=z by omega]

theorem edgeRoll {n x y : Int} {f : Wall} (h : Bool) (z : Int)
    (hf : ∀ a t, fine f x y a t = true) (_hn : 0 < n) (hnx : 4*x ≤ n)
    (hz : -n-x ≤ z) (hu : z < n+x) : roll f n (pos n h z) = f h z := by
  have left (a : Bool) (t : Int) (ht : t < -3*x) : f a t = ⟨true,false,a⟩ := by
    have hi := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hf a t)).1).2
    rw [ite_eq_left ht] at hi
    exact of_decide_eq_true hi
  have right (a : Bool) (t : Int) (ht : 3*x ≤ t) : f a t = ⟨true,false,!a⟩ := by
    have hi := (Bool.and_eq_true_iff.mp (hf a t)).2
    rw [ite_eq_left ht] at hi
    exact of_decide_eq_true hi
  by_cases l : z < -n
  · have eq : roll f n (pos n h z) = roll f n (pos n (!h) (z+2*n)) := by
      cases h
      · simpa [pos,show z+2*n+2*n=z+4*n by omega] using (rolls f n z).symm
      · rfl
    rw [eq,center _ _ _ _ (by omega) (by omega),right _ _ (by omega),left _ _ (by omega)]
    simp
  by_cases r : n ≤ z
  · have eq : roll f n (pos n h z) = roll f n (pos n (!h) (z-2*n)) := by
      cases h
      · simp [pos]
      · simpa [pos,show z-2*n+4*n=z+2*n by omega] using (rolls f n (z-2*n))
    rw [eq,center _ _ _ _ (by omega) (by omega),left _ _ (by omega),right _ _ (by omega)]
  exact center _ _ _ _ (by omega) (by omega)

theorem rollPaint {n x y : Int} (hn : 0<n) (hx : 0 ≤ x) (hu : 4*x ≤ n)
    (hy : 0 ≤ y) (hxy : y ≤ x) : Paint (4*n) (2*n+x) (2*n+y) := by
  have wf : Walls x y := by
    by_cases h : x=0
    · have hh : y=0 := by omega
      subst x; subst y
      refine ⟨fun h z => ⟨true,false,if z < 0 then h else !h⟩,?_⟩
      intro ph z
      by_cases l : z < 0
      · cases ph <;> simp [fine,Good,l,show ¬ 0 ≤ z by omega]
      · cases ph <;> simp [fine,Good,l,show 0 ≤ z by omega]
    exact allWalls (by omega) hy hxy
  obtain ⟨f,hf⟩ := wf
  let g := roll f n
  have hp : Period (4*n) g := rolls f n
  refine ⟨g,hp,?_⟩
  have mid (a : Bool) (z : Int) (hl : -n ≤ z) (hr : z < n) :
      Good (g (pos n a z-(2*n+x))) (g (pos n a z+(2*n+x)))
           (g (pos n a z-(2*n+y))) (g (pos n a z+(2*n+y))) (g (pos n a z)) = true := by
    have fw (b : Int) (hb : 0 ≤ b) (hh : b ≤ x) :
        g (pos n a z + (2*n+b)) = f (!a) (z+b) := by
      rw [← edgeRoll (n:=n) (!a) (z+b) hf hn hu (by omega) (by omega)]
      change g _ = g _
      cases a <;> simp only [pos,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
      · congr 1; omega
      · rw [show z+2*n+(2*n+b) = z+b+4*n by omega,hp]
    have bw (b : Int) (hb : 0 ≤ b) (hh : b ≤ x) :
        g (pos n a z - (2*n+b)) = f (!a) (z-b) := by
      rw [← edgeRoll (n:=n) (!a) (z-b) hf hn hu (by omega) (by omega)]
      change g _ = g _
      cases a <;> simp only [pos,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
      · rw [show z-b+2*n=z-(2*n+b)+4*n by omega,hp]
      · congr 1;omega
    rw [fw x hx (by omega),fw y hy hxy,bw x hx (by omega),bw y hy hxy,show g (pos n a z) = f a z from center n f a z hl hr]
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hf a z)).1).1
  intro i
  let r := (i+n)%(4*n)
  have h1 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have h2 : r < 4*n := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨a,z,hz,ht,eq⟩ : ∃ a z, -n ≤ z ∧ z<n ∧ pos n a z = r-n := by
    by_cases hh : r<2*n
    · exact ⟨false,r-n,by omega,by omega,rfl⟩
    · exact ⟨true,r-3*n,by omega,by omega,by simp [pos];omega⟩
  have mv (v : Int) : g (i+v)=g (pos n a z+v) := by
    rw [eq,← hp.mult (r-n+v) ((i+n)/(4*n))]
    have h0 := Int.ediv_mul_add_emod (i+n) (4*n)
    dsimp [r]
    congr 1;omega
  have last : g i = g (pos n a z) := by simpa using mv 0
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,mv,mv,mv,mv,last]
  simpa only [Int.sub_eq_add_neg] using mid a z hz ht


theorem signedPaint {n a b : Int} (hn : 0<n)
    (ha : -n ≤ 4*a ∧ 4*a ≤ n) (hb : -n ≤ 4*b ∧ 4*b ≤ n) :
    Paint (4*n) (2*n+a) (2*n+b) := by
  have top (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : 4*u≤n) (h2 : 4*v≤n) :
      Paint (4*n) (2*n+u) (2*n+v) := by
    by_cases h : v ≤ u
    · exact rollPaint hn hu h1 hv h
    exact (rollPaint hn hv h2 hu (by omega)).swap
  have left (v : Int) (hv : 0 ≤ v) (h2 : 4*v≤n) :
      Paint (4*n) (2*n+a) (2*n+v) := by
    by_cases h : 0 ≤ a
    · exact top a v h hv ha.2 h2
    exact (top (-a) v (by omega) hv (by omega) h2).rev.pull 1 1 1 0
      (by omega) (by omega) (by omega)
  by_cases h : 0 ≤ b
  · exact left b h hb.2
  exact (left (-b) (by omega) (by omega)).revR.pull 1 1 0 1 (by omega) (by omega) (by omega)

/-- j and its k-multiple are each within a sixteenth turn of a half-turn. -/
def Near (n k j q : Int) : Prop :=
   7*n ≤ 16*j ∧ 16*j ≤ 9*n ∧
   7*n ≤ 16*(k*j-q*n) ∧ 16*(k*j-q*n) ≤ 9*n

theorem nearPaint {n k j q : Int} (hn : 0<n) (h : Near n k j q) : Paint n 1 k := by
  unfold Near at h
  have hp := signedPaint (a:=4*j-2*n) (b:=4*(k*j-q*n)-2*n) hn (by omega) (by omega)
  exact hp.pull (4*j) j 0 q (by grind) (by omega) (by grind)

end GP
