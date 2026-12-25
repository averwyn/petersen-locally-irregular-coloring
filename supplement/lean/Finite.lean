import Base

set_option autoImplicit false
namespace GP

def upto (p : Nat → Bool) : Nat → Bool
| 0 => true
| n + 1 => p n && upto p n

theorem upto_ok {m i : Nat} {p : Nat → Bool} (h : upto p m = true) (hi : i < m) :
    p i = true := by
  induction m with
  | zero => omega
  | succ n ih =>
    simp only [upto, Bool.and_eq_true] at h
    by_cases h' : i = n
    · exact h' ▸ h.1
    exact ih h.2 (by omega)

def scan (lo hi : Int) (p : Int → Bool) : Bool :=
  upto (fun j => p (lo+(j:Int))) (hi-lo).toNat

theorem scan_ok {lo hi i : Int} {p : Int → Bool} (h : scan lo hi p = true)
    (hl : lo ≤ i) (hh : i < hi) : p i = true := by
  unfold scan at h
  have u := upto_ok (i := (i-lo).toNat) h (by omega)
  simpa only [show lo+(↑(i-lo).toNat:Int)=i by omega] using u

/-- An integer interval has a largest eligible integer if it has any. -/
theorem peak (P : Int → Prop) (l : Int) (n : Nat) (h : P l) :
    ∃ x, P x ∧ l ≤ x ∧ x ≤ l+n ∧ ∀ y, P y → y ≤ l+n → y ≤ x := by
  induction n with
  | zero => exact ⟨l,h,by omega,by omega,fun y _ yh => by omega⟩
  | succ n ih =>
    by_cases ht : P (l+(n+1:Nat))
    · exact ⟨_,ht,by omega,by omega,fun _ _ hh => hh⟩
    obtain ⟨x,hx,hl,hu,hm⟩ := ih
    refine ⟨x,hx,hl,by omega,fun y hy hy' => hm y hy ?_⟩
    have : y ≠ l+(n+1:Nat) := fun e => ht (e ▸ hy)
    omega

end GP
