import Isomorphism
import Incidence
import Exceptions

set_option autoImplicit false
namespace GP

variable {n : Nat} (hn : 0<n) (k : Nat)

/-- The least size of a colour palette. A colour class is tested using
the two endpoints of every edge and the set of all edges incident to each. -/
def IndexIs (m : Nat) : Prop :=
  (∃ f : Edge n → Fin m, LocallyIrregular hn k f) ∧
    ∀ r, r<m → ¬∃ f : Edge n → Fin r, LocallyIrregular hn k f

theorem indices (hk : 1≤k) (hk' : 2*k<n) (m : Nat) :
    IndexIs hn k m ↔ ExactIndex hn k m := by
  simp only [IndexIs,ExactIndex,Colourable,endpoint_iff hn k hk hk']

private theorem normalIndex (hk : 1≤k) (hk' : 2*k<n) (g : Girth5 hn k)
    (e7 : n=7 → k≠2 ∧ k≠3) (e11 : n=11 → k≠2 ∧ k≠5) :
    IndexIs hn k 2 := by
  obtain ⟨two,one⟩ := conjecture53 hn k hk hk' g e7 e11
  refine (indices hn k hk hk' 2).mpr ⟨two,fun r hr => ?_⟩
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · exact zero_impossible hn k
  · exact one

/-- Lužar et al., Conjecture 5.3 (arXiv:2210.04649, p.15).
The exceptions are excluded up to isomorphism of undirected graphs. -/
theorem paper53 (hk : 1≤k) (hk' : 2*k<n) (g : Girth5 hn k)
    (e7 : ¬Isomorphic hn k (m:=7) (by decide) 2)
    (e11 : ¬Isomorphic hn k (m:=11) (by decide) 2) : IndexIs hn k 2 := by
  apply normalIndex hn k hk hk' g
  · intro h
    subst n
    exact ⟨fun h => by subst k; exact e7 (isoSelf _ _), fun h => by subst k; exact e7 iso73⟩
  · intro h
    subst n
    exact ⟨fun h => by subst k; exact e11 (isoSelf _ _), fun h => by subst k; exact e11 iso115⟩

/-- Exact answer including both alternate labellings of the exceptions. -/
theorem classification (hk : 1≤k) (hk' : 2*k<n) (g : Girth5 hn k) :
    IndexIs hn k (if (n=7 ∧ (k=2 ∨ k=3)) ∨ (n=11 ∧ (k=2 ∨ k=5)) then 3 else 2) := by
  split
  · rename_i h
    apply (indices hn k hk hk' 3).mpr
    rcases h with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
    · exact exact72
    · exact exact73
    · exact exact112
    · exact exact115
  · exact normalIndex hn k hk hk' g (by omega) (by omega)

theorem exceptions :
    IndexIs (n:=7) (by decide) 2 3 ∧ IndexIs (n:=7) (by decide) 3 3 ∧
    IndexIs (n:=11) (by decide) 2 3 ∧ IndexIs (n:=11) (by decide) 5 3 :=
  ⟨(indices _ _ (by decide) (by decide) _).mpr exact72,
   (indices _ _ (by decide) (by decide) _).mpr exact73,
   (indices _ _ (by decide) (by decide) _).mpr exact112,
   (indices _ _ (by decide) (by decide) _).mpr exact115⟩

set_option pp.explicit true in
#check paper53
#check classification
#print axioms paper53
#print axioms classification
#print axioms exceptions
end GP
