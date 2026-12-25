import Families
import Near

set_option maxHeartbeats 1400000
namespace GP

/-- Normalised parameters for a generalized Petersen graph of girth at least 5. -/
def Admissible (n k : Int) : Prop :=
  2 ≤ k ∧ 2*k < n ∧ 3*k ≠ n ∧ 4*k ≠ n

def Exceptional (n k : Int) : Prop :=
  (n=7 ∧ (k=2 ∨ k=3)) ∨ (n=11 ∧ (k=2 ∨ k=5))

def SmallRel (a b : Int) : Prop :=
  1 ≤ b ∧ a+b ≤ 7 ∧ b-a ≤ 7 ∧ (a+b)%2 ≠ 0

theorem small_zero {n k b q : Int} (h : Admissible n k)
    (hn : 42 ≤ n) (e : b*k = q*n) (s : SmallRel 0 b) : Paint n 1 k := by
  unfold SmallRel at s
  unfold Admissible at h
  have hs : b=1 ∨ b=3 ∨ b=5 ∨ b=7 := by omega
  have bound : 0 < q ∧ q < 4 := by
    constructor
    · apply Int.lt_of_mul_lt_mul_right (a:=n) _ (by omega)
      rw [← e,Int.zero_mul]
      exact Int.mul_pos (by omega) (by omega)
    · apply Int.lt_of_mul_lt_mul_right (a:=n) _ (by omega)
      rw [← e]
      have hi := Int.mul_le_mul_of_nonneg_right (show b ≤ 7 by omega) (show 0 ≤ k by omega)
      omega
  by_cases x51 : b=5 ∧ q=1
  · obtain ⟨rfl,rfl⟩ := x51
    have h1 : 5*(n/5) = n := by omega
    have h2 : 1*(n/5) = k := by omega
    have g := family115 (n/5) (by omega)
    rw [h1,h2] at g
    exact g
  by_cases x52 : b=5 ∧ q=2
  · obtain ⟨rfl,rfl⟩ := x52
    have h1 : 5*(n/5) = n := by omega
    have h2 : 2*(n/5) = k := by omega
    have g := family125 (n/5) (by omega)
    rw [h1,h2] at g
    exact g
  by_cases x71 : b=7 ∧ q=1
  · obtain ⟨rfl,rfl⟩ := x71
    have h1 : 7*(n/7) = n := by omega
    have h2 : 1*(n/7) = k := by omega
    have g := family117 (n/7) (by omega)
    rw [h1,h2] at g
    exact g
  by_cases x72 : b=7 ∧ q=2
  · obtain ⟨rfl,rfl⟩ := x72
    have h1 : 7*(n/7) = n := by omega
    have h2 : 2*(n/7) = k := by omega
    have g := family127 (n/7) (by omega)
    rw [h1,h2] at g
    exact g
  by_cases x73 : b=7 ∧ q=3
  · obtain ⟨rfl,rfl⟩ := x73
    have h1 : 7*(n/7) = n := by omega
    have h2 : 3*(n/7) = k := by omega
    have g := family137 (n/7) (by omega)
    rw [h1,h2] at g
    exact g
  have qs : q=1 ∨ q=2 ∨ q=3 := by omega
  rcases hs with rfl|rfl|rfl|rfl <;> rcases qs with rfl|rfl|rfl <;> omega

theorem smallPaint {n k b q a : Int} (h : Admissible n k)
    (hn : 42 ≤ n) (e : b*k = q*n+a) (s : SmallRel a b) : Paint n 1 k := by
  by_cases ha : a=0
  · subst a
    rw [Int.add_zero] at e
    exact small_zero h hn e s
  unfold SmallRel at s
  by_cases e1 : b = 1
  · subst b
    have poss : a = -6 ∨ a = -4 ∨ a = -2 ∨ a = 2 ∨ a = 4 ∨ a = 6 := by omega
    rcases poss with rfl | rfl | rfl | rfl | rfl | rfl
    · have t := family161 n (by omega)
      rw [Int.one_mul] at t
      exact t.revR.pull 1 1 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family141 n (by omega)
      rw [Int.one_mul] at t
      exact t.revR.pull 1 1 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family121 n (by omega)
      rw [Int.one_mul] at t
      exact t.revR.pull 1 1 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family121 n (by omega)
      rw [Int.one_mul] at t
      exact t.pull 1 1 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family141 n (by omega)
      rw [Int.one_mul] at t
      exact t.pull 1 1 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family161 n (by omega)
      rw [Int.one_mul] at t
      exact t.pull 1 1 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
  by_cases e2 : b = 2
  · subst b
    have poss : a = -5 ∨ a = -3 ∨ a = -1 ∨ a = 1 ∨ a = 3 ∨ a = 5 := by omega
    rcases poss with rfl | rfl | rfl | rfl | rfl | rfl
    · have t := family251 n (by omega)
      rw [Int.one_mul] at t
      exact t.revR.pull 2 2 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family231 n (by omega)
      rw [Int.one_mul] at t
      exact t.revR.pull 2 2 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family121 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.revR.pull 2 2 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family121 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.pull 2 2 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family231 n (by omega)
      rw [Int.one_mul] at t
      exact t.pull 2 2 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family251 n (by omega)
      rw [Int.one_mul] at t
      exact t.pull 2 2 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
  by_cases e3 : b = 3
  · subst b
    have poss : a = -4 ∨ a = -2 ∨ a = 2 ∨ a = 4 := by omega
    rcases poss with rfl | rfl | rfl | rfl
    · have t := family341 n (by omega)
      rw [Int.one_mul] at t
      exact t.revR.pull 3 3 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family231 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.revR.pull 3 3 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family231 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.pull 3 3 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family341 n (by omega)
      rw [Int.one_mul] at t
      exact t.pull 3 3 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
  by_cases e4 : b = 4
  · subst b
    have poss : a = -3 ∨ a = -1 ∨ a = 1 ∨ a = 3 := by omega
    rcases poss with rfl | rfl | rfl | rfl
    · have t := family341 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.revR.pull 4 4 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family141 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.revR.pull 4 4 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family141 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.pull 4 4 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family341 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.pull 4 4 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
  by_cases e5 : b = 5
  · subst b
    have poss : a = -2 ∨ a = 2 := by omega
    rcases poss with rfl | rfl
    · have t := family251 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.revR.pull 5 5 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family251 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.pull 5 5 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
  by_cases e6 : b = 6
  · subst b
    have poss : a = -1 ∨ a = 1 := by omega
    rcases poss with rfl | rfl
    · have t := family161 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.revR.pull 6 6 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
    · have t := family161 n (by omega)
      rw [Int.one_mul] at t
      exact t.swap.pull 6 6 0 q (by grind) (by omega) (by rw [Int.mul_comm k];omega)
  omega

theorem large {n k : Int} (h : Admissible n k) (hn : 320 ≤ n) : Paint n 1 k := by
  have hk := h.1
  obtain ⟨b,q,a,u⟩ := cover8 n k (by omega) (by omega) h.2.1
  by_cases e : SmallRel a b
  · exact smallPaint h (by omega) u.2.2.2.2.1 e
  apply wide u hn
  have hb := u.1
  unfold SmallRel at e
  omega

end GP
