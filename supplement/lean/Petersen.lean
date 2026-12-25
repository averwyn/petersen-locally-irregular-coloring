import Graph
import Small
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace GP

abbrev Vertex (n : Nat) := Bool × Fin n
variable {n : Nat} (hn : 0<n) (k : Nat)

def u (i : Int) : Vertex n := (false,col hn i)
def v (i : Int) : Vertex n := (true,col hn i)
def ends : Edge n → Vertex n × Vertex n
| .outer i => (u hn i.val,u hn (i.val+1 : Int))
| .inner i => (v hn i.val,v hn ((i.val:Int)+k))
| .rung i => (u hn i.val,v hn i.val)
def Adj (x y : Vertex n) := ∃ e : Edge n, ends hn k e = (x,y) ∨ ends hn k e = (y,x)

/-- A simple graph of girth at least five has neither a triangle nor a 4-cycle. -/
def Girth5 : Prop :=
  (∀ x y z, x ≠ y → y ≠ z → z ≠ x →
    Adj hn k x y → Adj hn k y z → Adj hn k z x → False) ∧
  (∀ x y z w, x ≠ y → y ≠ z → z ≠ w → w ≠ x → x ≠ z → y ≠ w →
    Adj hn k x y → Adj hn k y z → Adj hn k z w → Adj hn k w x → False)

theorem colPlus (i s : Int) : col hn ((col hn i).val+s) = col hn (i+s) := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [valCol,valCol,valCol,Int.add_emod (i%n),Int.emod_emod,←Int.add_emod]

theorem colSelf (i : Int) : col hn (col hn i).val = col hn i := by
  simpa using colPlus hn i 0

theorem adjI (i : Int) : Adj hn k (v hn i) (v hn (i+k)) := by
  refine ⟨.inner (col hn i),Or.inl ?_⟩
  simp only [ends,v,colPlus,colSelf]

theorem adjO (i : Int) : Adj hn k (u hn i) (u hn (i+1)) := by
  refine ⟨.outer (col hn i),Or.inl ?_⟩
  simp only [ends,u,colPlus,colSelf]

theorem adjR (i : Int) : Adj hn k (u hn i) (v hn i) := by
  refine ⟨.rung (col hn i),Or.inl ?_⟩
  simp only [ends,u,v,colSelf]

theorem Adj.flip {x y : Vertex n} {k : Nat} {hn : 0<n} (a : Adj hn k x y) :
    Adj hn k y x := by
  obtain ⟨e,h⟩ := a
  exact ⟨e,h.symm⟩

theorem distinct (i j : Int) (h : 0 ≤ i) (l : i < j) (r : j < n) : col hn i ≠ col hn j := by
  intro e
  have hh : ((col hn i).val:Int)=(col hn j).val := by rw [e]
  rw [valCol,valCol,Int.emod_eq_of_lt h (by omega),Int.emod_eq_of_lt (by omega) r] at hh
  omega

theorem admissible (hk : 1 ≤ k) (hk' : 2*k<n) (g : Girth5 hn k) : Admissible n k := by
  have endV : v hn n = v hn 0 := by
    have hh := colStep hn 0
    simp only [Int.zero_add] at hh
    simp only [v,hh]
  have dv (i j : Int) (l : 0≤i) (h : i<j) (r : j<n) : v hn i ≠ v hn j :=
    fun h' => distinct hn i j l h r (congrArg Prod.snd h')
  have e1 : k≠1 := by
    intro ek
    subst k
    have d01 := distinct hn 0 1 (by omega) (by omega) (by omega)
    refine g.2 (u hn 0) (u hn 1) (v hn 1) (v hn 0)
      (fun e => d01 (congrArg Prod.snd e)) (by simp [u,v])
      (fun e => d01 (congrArg Prod.snd e.symm)) (by simp [v,u]) (by simp [u,v]) (by simp [u,v])
      (adjO hn 1 0) (adjR hn 1 1) (adjI hn 1 0).flip (adjR hn 1 0).flip
  refine ⟨by omega,by omega,?_,?_⟩
  · intro he
    have b := adjI hn k k
    have c := adjI hn k (2*k)
    rw [show (k:Int)+k=2*k by omega] at b
    rw [show 2*(k:Int)+k=n by omega,endV] at c
    exact g.1 (v hn 0) (v hn k) (v hn (2*k))
      (dv _ _ (by omega) (by omega) (by omega)) (dv _ _ (by omega) (by omega) (by omega))
      (dv _ _ (by omega) (by omega) (by omega)).symm
      (by simpa using adjI hn k 0) b c
  · intro he
    have b := adjI hn k k
    have c := adjI hn k (2*k)
    have d := adjI hn k (3*k)
    rw [show (k:Int)+k=2*k by omega] at b
    rw [show 2*(k:Int)+k=3*k by omega] at c
    rw [show 3*(k:Int)+k=n by omega,endV] at d
    exact g.2 (v hn 0) (v hn k) (v hn (2*k)) (v hn (3*k))
      (dv _ _ (by omega) (by omega) (by omega)) (dv _ _ (by omega) (by omega) (by omega))
      (dv _ _ (by omega) (by omega) (by omega)) (dv _ _ (by omega) (by omega) (by omega)).symm
      (dv _ _ (by omega) (by omega) (by omega)) (dv _ _ (by omega) (by omega) (by omega))
      (by simpa using adjI hn k 0) b c d

/-- Lužar et al., arXiv:2210.04649, Conjecture 5.3, in standard GP parameters. -/
theorem conjecture53 (hk : 1 ≤ k) (hk' : 2*k<n) (g : Girth5 hn k)
    (e7 : n=7 → k≠2 ∧ k≠3) (e11 : n=11 → k≠2 ∧ k≠5) :
    Colourable hn k 2 ∧ ¬ Colourable hn k 1 := by
  have a := admissible hn k hk hk' g
  have exc : ¬Exceptional n k := by
    unfold Exceptional
    by_cases h7 : n=7
    · have h := e7 h7; omega
    by_cases h11 : n=11
    · have h := e11 h11; omega
    omega
  exact ⟨(equivalence hn k).mp (allPaint n k a exc),one_impossible hn k⟩

#print axioms conjecture53
end GP
