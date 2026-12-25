import Graph
import No7
import No11
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace GP

private def valid3 {n : Nat} (hn : 0<n) (k : Nat) (f : Edge n → Fin 3) (i : Int) : Bool :=
  let a := f (.outer (col hn i))
  let b := f (.inner (col hn i))
  let c := f (.rung (col hn i))
  decide (outerDeg hn f i a ≠ outerDeg hn f (i+1) a ∧
    innerDeg hn k f i b ≠ innerDeg hn k f (i+k) b ∧
    outerDeg hn f i c ≠ innerDeg hn k f i c)

private theorem cover {n : Nat} {hn : 0<n} {k : Nat} (f : Edge n → Fin 3)
    (h : ∀ j : Fin n, valid3 hn k f j.val=true) : Colourable hn k 3 := by
  have p : Period n (valid3 hn k f) := by
    intro i
    simp only [valid3,outerDeg,innerDeg,Int.add_sub_cancel]
    simp only [show i+n-1=i-1+n by omega,show i+n+1=i+1+n by omega,
               show i+n-k=i-k+n by omega,show i+n+k=i+k+n by omega,colStep]
  refine ⟨f,fun i => ?_⟩
  have hi := h (col hn i)
  rw [valCol,p.wrap] at hi
  exact of_decide_eq_true hi

theorem no73 : ¬ Paint 7 1 3 := by
  intro h
  exact Refute.D7.impossible (h.swap.revR.pull 3 3 0 1 (by decide) (by decide) (by decide))

theorem no115 : ¬ Paint 11 1 5 := by
  intro h
  exact Refute.D11.impossible (h.swap.revR.pull 5 5 0 1 (by decide) (by decide) (by decide))

def ExactIndex {n : Nat} (hn : 0<n) (k m : Nat) : Prop :=
  Colourable hn k m ∧ ∀ r, r<m → ¬ Colourable hn k r

theorem zero_impossible {n : Nat} (hn : 0<n) (k : Nat) : ¬Colourable hn k 0 := by
  rintro ⟨f,_⟩
  exact Fin.elim0 (f (.rung ⟨0,hn⟩))

private theorem exactThree {n : Nat} {hn : 0<n} {k : Nat}
    (a : Colourable hn k 3) (b : ¬Paint n 1 k) : ExactIndex hn k 3 := by
  refine ⟨a,fun r hr => ?_⟩
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · exact zero_impossible hn k
  · exact one_impossible hn k
  · exact fun h => b ((equivalence hn k).mpr h)

private def witness72 : Edge 7 → Fin 3
  | .outer j => ([2, 2, 0, 1, 1, 0, 0] : List (Fin 3)).getD j.val 0
  | .inner j => ([1, 2, 2, 0, 2, 0, 0] : List (Fin 3)).getD j.val 0
  | .rung j => ([1, 2, 0, 1, 1, 0, 0] : List (Fin 3)).getD j.val 0

theorem exact72 : ExactIndex (n:=7) (by decide) 2 3 :=
  exactThree (cover witness72 (by decide +kernel)) Refute.D7.impossible

private def witness73 : Edge 7 → Fin 3
  | .outer j => ([0, 2, 2, 2, 2, 2, 0] : List (Fin 3)).getD j.val 0
  | .inner j => ([1, 1, 0, 0, 0, 0, 0] : List (Fin 3)).getD j.val 0
  | .rung j => ([0, 1, 2, 1, 2, 0, 0] : List (Fin 3)).getD j.val 0

theorem exact73 : ExactIndex (n:=7) (by decide) 3 3 :=
  exactThree (cover witness73 (by decide +kernel)) no73

private def witness112 : Edge 11 → Fin 3
  | .outer j => ([2, 1, 1, 2, 2, 0, 0, 1, 1, 0, 0] : List (Fin 3)).getD j.val 0
  | .inner j => ([0, 0, 0, 2, 1, 2, 0, 0, 1, 0, 0] : List (Fin 3)).getD j.val 0
  | .rung j => ([2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] : List (Fin 3)).getD j.val 0

theorem exact112 : ExactIndex (n:=11) (by decide) 2 3 :=
  exactThree (cover witness112 (by decide +kernel)) Refute.D11.impossible

private def witness115 : Edge 11 → Fin 3
  | .outer j => ([2, 2, 1, 1, 2, 1, 1, 0, 1, 1, 0] : List (Fin 3)).getD j.val 0
  | .inner j => ([1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] : List (Fin 3)).getD j.val 0
  | .rung j => ([1, 2, 1, 1, 1, 2, 0, 0, 2, 0, 0] : List (Fin 3)).getD j.val 0

theorem exact115 : ExactIndex (n:=11) (by decide) 5 3 :=
  exactThree (cover witness115 (by decide +kernel)) no115

end GP
