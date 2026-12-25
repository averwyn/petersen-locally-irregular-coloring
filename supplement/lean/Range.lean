import ShortRelations
set_option autoImplicit false
namespace GP
def single (n k : Int) (bits : Nat) : Bool :=
  let f := fun i : Int => digit bits (i%n)
  scan 0 n (fun i => Good (f (i-1)) (f (i+1)) (f (i-k)) (f (i+k)) (f i))

theorem single_ok {n k : Int} {bits : Nat} (hn : 0<n) (ht : single n k bits=true) :
    Paint n 1 k := by
  let f := fun i : Int => digit bits (i%n)
  have hp : Period n f := by intro i; simp [f,Int.add_emod_right]
  let test := fun i => Good (f (i-1)) (f (i+1)) (f (i-k)) (f (i+k)) (f i)
  have htest : Period n test := by
    intro i
    unfold test
    rw [show i+n-1=i-1+n by omega,show i+n+1=i+1+n by omega,
        show i+n-k=i-k+n by omega, show i+n+k=i+k+n by omega]
    simp only [hp _]
  refine ⟨f,hp,fun i => ?_⟩
  change test i = true
  rw [← htest.wrap]
  exact scan_ok (p:=test) ht (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos i hn)

instance (n k : Int) : Decidable (Admissible n k) := by unfold Admissible; infer_instance
instance (n k : Int) : Decidable (Exceptional n k) := by unfold Exceptional; infer_instance
instance (a b : Int) : Decidable (SmallRel a b) := by unfold SmallRel; infer_instance
instance (n k j q : Int) : Decidable (Near n k j q) := by unfold Near; infer_instance

/-- Untrusted certificate: a byte gives a circle projection, a short relation,
    or a pointer to an explicit word. -/
def probe (n k : Int) (tag raw : Nat) : Bool :=
  if Admissible n k ∧ ¬ Exceptional n k then
    if tag<170 then
      let j : Int := tag
      decide (Near n k j (k*j/n))
    else if tag<224 then
      let b : Int := (tag-170)%8
      let q : Int := (tag-170)/8
      decide (42≤n ∧ SmallRel (b*k-q*n) b)
    else single n k (raw >>> ((tag-224)*3*n.toNat))
  else true

theorem probe_ok {n k : Int} {tag raw : Nat} (a : Admissible n k) (b : ¬Exceptional n k)
    (h : probe n k tag raw=true) : Paint n 1 k := by
  have hn : 0<n := by unfold Admissible at a;omega
  unfold probe at h
  rw [ite_eq_left (And.intro a b)] at h
  split at h
  · exact nearPaint hn (of_decide_eq_true h)
  split at h
  · have u := of_decide_eq_true h
    exact smallPaint (q:=(((tag:Int)-170)/8)) a u.1 (by omega) u.2
  · exact single_ok hn h

def slice (n : Int) (tags raw : Nat) : Bool :=
  scan 2 ((n+1)/2) (fun k => probe n k ((tags >>> (8*k.toNat))%256) raw)

def Done (n : Int) := ∀ k, Admissible n k → ¬Exceptional n k → Paint n 1 k

theorem slice_ok (n : Int) (tags raw : Nat) (h : slice n tags raw=true) : Done n := by
  intro k a b
  unfold slice at h
  exact probe_ok a b (scan_ok (i:=k) h a.1 (by have := a.2.1;omega))
end GP
