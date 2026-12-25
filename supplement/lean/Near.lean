import Circle
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GP

def Approximant (n k b q a : Int) : Prop :=
  1 ≤ b ∧ b ≤ 8 ∧ -n ≤ 8*a ∧ 8*a ≤ n ∧ b*k = q*n+a ∧
  ∃ l r : Int, q*l = b*r+1

/-- A finite set of adjacent Farey fractions suffices for the entire interval. -/
theorem cover8 (n k : Int) (_hn : 0<n) (hk : 0<k) (h2 : 2*k < n) :
    ∃ b q a, Approximant n k b q a := by

  by_cases e0_1 : -n ≤ 8*(1*k-0*n) ∧ 8*(1*k-0*n) ≤ n
  · exact ⟨1,0,1*k-0*n,by decide,by decide,e0_1.1,e0_1.2,by omega,0,-1,by decide⟩
  by_cases e1_2 : -n ≤ 8*(2*k-1*n) ∧ 8*(2*k-1*n) ≤ n
  · exact ⟨2,1,2*k-1*n,by decide,by decide,e1_2.1,e1_2.2,by omega,1,0,by decide⟩
  by_cases e1_3 : -n ≤ 8*(3*k-1*n) ∧ 8*(3*k-1*n) ≤ n
  · exact ⟨3,1,3*k-1*n,by decide,by decide,e1_3.1,e1_3.2,by omega,1,0,by decide⟩
  by_cases e1_4 : -n ≤ 8*(4*k-1*n) ∧ 8*(4*k-1*n) ≤ n
  · exact ⟨4,1,4*k-1*n,by decide,by decide,e1_4.1,e1_4.2,by omega,1,0,by decide⟩
  by_cases e1_5 : -n ≤ 8*(5*k-1*n) ∧ 8*(5*k-1*n) ≤ n
  · exact ⟨5,1,5*k-1*n,by decide,by decide,e1_5.1,e1_5.2,by omega,1,0,by decide⟩
  by_cases e2_5 : -n ≤ 8*(5*k-2*n) ∧ 8*(5*k-2*n) ≤ n
  · exact ⟨5,2,5*k-2*n,by decide,by decide,e2_5.1,e2_5.2,by omega,3,1,by decide⟩
  by_cases e1_6 : -n ≤ 8*(6*k-1*n) ∧ 8*(6*k-1*n) ≤ n
  · exact ⟨6,1,6*k-1*n,by decide,by decide,e1_6.1,e1_6.2,by omega,1,0,by decide⟩
  by_cases e1_7 : -n ≤ 8*(7*k-1*n) ∧ 8*(7*k-1*n) ≤ n
  · exact ⟨7,1,7*k-1*n,by decide,by decide,e1_7.1,e1_7.2,by omega,1,0,by decide⟩
  by_cases e2_7 : -n ≤ 8*(7*k-2*n) ∧ 8*(7*k-2*n) ≤ n
  · exact ⟨7,2,7*k-2*n,by decide,by decide,e2_7.1,e2_7.2,by omega,4,1,by decide⟩
  by_cases e3_7 : -n ≤ 8*(7*k-3*n) ∧ 8*(7*k-3*n) ≤ n
  · exact ⟨7,3,7*k-3*n,by decide,by decide,e3_7.1,e3_7.2,by omega,5,2,by decide⟩
  by_cases e1_8 : -n ≤ 8*(8*k-1*n) ∧ 8*(8*k-1*n) ≤ n
  · exact ⟨8,1,8*k-1*n,by decide,by decide,e1_8.1,e1_8.2,by omega,1,0,by decide⟩
  by_cases e3_8 : -n ≤ 8*(8*k-3*n) ∧ 8*(8*k-3*n) ≤ n
  · exact ⟨8,3,8*k-3*n,by decide,by decide,e3_8.1,e3_8.2,by omega,3,1,by decide⟩
  omega

theorem cheap {n b a x : Int} (ha : 0 ≤ a) (hb : 1≤b)
    (ha8 : 8*a≤n) (hx : -b≤x ∧ x≤b) :
    -(b*n) ≤ 8*a*x ∧ 8*a*x ≤ b*n := by
  have e1 := Int.mul_le_mul_of_nonneg_left hx.1 (show 0≤8*a by omega)
  have e2 := Int.mul_le_mul_of_nonneg_left hx.2 (show 0≤8*a by omega)
  have e3 := Int.mul_le_mul_of_nonneg_right ha8 (show 0≤b by omega)
  grind

theorem cutoff {n b a x : Int} (hn : 320≤n) (hb : 1≤b) (hb8 : b≤8) (ha : 0≤a)
    (ha8 : 8*a≤n) (hs : 9≤a+b) (hx : -b≤x ∧ x≤b) :
    ∃ d : Int, -n ≤ 8*(x+2*b*d) ∧ 8*(x+2*b*d) ≤ n ∧
      (8-b)*n ≤ 8*a*(x+2*b*d) ∧ 8*a*(x+2*b*d) ≤ (8+b)*n := by
  let P (d : Int) := 8*(x+2*b*d) ≤ n ∧ 8*a*(x+2*b*d) ≤ (8+b)*n
  have h0 : P 0 := by
    have h := cheap ha hb ha8 hx
    simp only [P,Int.mul_zero,Int.add_zero,Int.add_mul]
    omega
  obtain ⟨d,ht,hd,_,hm⟩ := peak P 0 n.toNat h0
  let z := x+2*b*d
  have h1 : 8*z ≤ n := ht.1
  have h2 : 8*a*z ≤ (8+b)*n := ht.2
  have h3 : x+2*d ≤ z := by
    have h := Int.mul_le_mul_of_nonneg_right hb hd
    unfold z; grind
  have hnxt : ¬P (d+1) := by
    intro h
    have hi := hm (d+1) h (by omega)
    omega
  simp only [P,show x+2*b*(d+1) = z+2*b by unfold z; grind] at hnxt
  refine ⟨d,show -n ≤ 8*z by omega,h1,?_,h2⟩
  change (8-b)*n ≤ 8*a*z
  by_cases h : n < 8*(z+2*b)
  · have hz : 0 ≤ z := by omega
    have bound : 16*b*(9-b)≤n := by
      have aux : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 := by omega
      rcases aux with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have s1 := Int.mul_le_mul_of_nonneg_right (show 9-b≤a by omega) hz
    have s2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h) (show 0≤9-b by omega)
    grind
  · have big : (8+b)*n < 8*a*(z+2*b) := by omega
    have s := Int.mul_le_mul_of_nonneg_left ha8 (show 0 ≤ b by omega)
    grind

/-- Resolve the inhomogeneous congruence for a prescribed parity. -/
theorem initial {n k b q a e : Int} (ap : Approximant n k b q a)
    (he : (b-a-e)%2 = 0) :
    ∃ j r : Int, -b ≤ 2*j-n ∧ 2*j-n ≤ b ∧ 2*q*j+a-b = 2*b*r-e := by
  obtain ⟨hb,h8,_,_,_,l,p,bez⟩ := ap
  let t := (b-a-e)/2
  have ht : 2*t = b-a-e := by unfold t;omega
  let j := l*t
  let w := (n+b-2*j)/(2*b)
  have hw : -b ≤ 2*(j+b*w)-n ∧ 2*(j+b*w)-n ≤ b := by
    have h := Int.emod_add_mul_ediv (n+b-2*j) (2*b)
    have u := Int.emod_lt_of_pos (n+b-2*j) (show 0<2*b by omega)
    have v := Int.emod_nonneg (n+b-2*j) (show 2*b ≠ 0 by omega)
    change (n+b-2*j)%(2*b)+2*b*w=n+b-2*j at h
    rw [Int.mul_assoc] at h
    rw [Int.mul_add]
    omega
  refine ⟨_,p*t+q*w,hw.1,hw.2,?_⟩
  unfold j
  have u := congrArg (fun z => z*t) bez

  grind

theorem wide {n k b q a : Int} (ap : Approximant n k b q a)
    (hn : 320 ≤ n) (hs : (a+b)%2=0 ∨ a+b≥9 ∨ b-a≥9) :
    Paint n 1 k := by
  let e := (b-a)%2
  have parity : (b-a-e)%2=0 := by unfold e;omega
  obtain ⟨j,r,hl,hu,he⟩ := initial ap parity
  obtain ⟨hb,hb8,haL,haU,hk,_⟩ := ap
  let s : Int := if a<0 then -1 else 1
  let A := s*a
  let x := s*(2*j-n)
  have sd : s=1 ∨ s= -1 := by unfold s; split <;> omega
  have ah : 0 ≤ A ∧ 8*A ≤ n ∧ (e=0 ∨ (e=1 ∧ 9≤A+b)) := by
    unfold A s e; split <;> omega
  have hi : -b≤x ∧ x≤b := by unfold x;rcases sd with e|e <;> rw [e] <;> omega
  obtain ⟨d,h1,h2,h3,h4⟩ : ∃ d : Int, -n ≤ 8*(x+2*b*d) ∧ 8*(x+2*b*d) ≤ n ∧
      (8*e-b)*n ≤ 8*A*(x+2*b*d) ∧ 8*A*(x+2*b*d) ≤ (8*e+b)*n := by
    rcases ah.2.2 with hz|⟨hz,hs'⟩
    · have h := cheap ah.1 hb ah.2.1 hi
      refine ⟨0,?_⟩
      simp only [hz,Int.mul_zero,Int.add_zero,Int.zero_add,Int.zero_sub,Int.neg_mul]
      omega
    · rw [hz,Int.mul_one]
      exact cutoff hn hb hb8 ah.1 ah.2.1 hs' hi
  let J := j+b*(s*d)
  let R := r+q*(s*d)
  have eq : 2*q*J+a-b = 2*b*R-e := by unfold J R; grind
  have rel : b*(2*(k*J-R*n)-n) = a*(2*J-n)-e*n := by
    have p := congrArg (fun t => t*n) eq
    have u := congrArg (fun t => t*J) hk

    grind
  have l1 : -n ≤ 8*(2*J-n) ∧ 8*(2*J-n) ≤ n := by
    unfold x at h1 h2
    unfold J
    rcases sd with l|l <;> rw [l] at h1 h2 ⊢ <;> grind
  have alt : 8*A*(x+2*b*d) = 8*(a*(2*J-n)) := by
    unfold A x J
    rcases sd with l|l <;> rw [l] <;> grind
  have l2 : -n ≤ 8*(2*(k*J-R*n)-n) ∧ 8*(2*(k*J-R*n)-n) ≤ n := by
    rw [alt] at h3 h4
    constructor
    · apply Int.le_of_mul_le_mul_left (a:=b) _ (by omega)
      grind
    · apply Int.le_of_mul_le_mul_left (a:=b) _ (by omega)
      grind
  apply nearPaint (j:=J) (q:=R) (by omega)
  unfold Near; omega

end GP
