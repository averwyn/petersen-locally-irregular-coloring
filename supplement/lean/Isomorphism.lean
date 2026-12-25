import Petersen
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace GP

/-- A bijective relabelling preserving and reflecting undirected adjacency. -/
def Isomorphic {n m : Nat} (hn : 0<n) (k : Nat) (hm : 0<m) (l : Nat) : Prop :=
  ∃ (f : Vertex n → Vertex m) (g : Vertex m → Vertex n),
    (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
    ∀ x y, Adj hn k x y ↔ Adj hm l (f x) (f y)

theorem isoSelf {n : Nat} (hn : 0<n) (k : Nat) : Isomorphic hn k hn k :=
  ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩

namespace Relabel
variable {n : Nat} {hn : 0<n} {k l : Nat}

def matchEdge (hn : 0<n) (k l : Nat) (f : Vertex n → Vertex n) (t : Edge n → Edge n)
    (e : Edge n) : Bool :=
  let (x,y) := ends hn k e
  let z := ends hn l (t e)
  decide (z = (f x,f y) ∨ z = (f y,f x))

def checkAll (hn : 0<n) (k l : Nat) (f : Vertex n → Vertex n) (t : Edge n → Edge n) :=
  ∀ i, matchEdge hn k l f t (.outer i)=true ∧ matchEdge hn k l f t (.inner i)=true ∧
    matchEdge hn k l f t (.rung i)=true

theorem sends {f : Vertex n → Vertex n} {t : Edge n → Edge n}
    (c : checkAll hn k l f t) {x y : Vertex n} (a : Adj hn k x y) : Adj hn l (f x) (f y) := by
  obtain ⟨e,he⟩ := a
  have m : matchEdge hn k l f t e=true := by
    cases e with
    | outer i => exact (c i).1
    | inner i => exact (c i).2.1
    | rung i => exact (c i).2.2
  refine ⟨t e,?_⟩
  unfold matchEdge at m
  rcases he with h|h
  · rw [h] at m
    exact of_decide_eq_true m
  · rw [h] at m
    exact (of_decide_eq_true m).symm

def vertexMap (hn : 0<n) (a : Int) (x : Vertex n) : Vertex n :=
  (!x.1,col hn (a*x.2.val))

def toTwo (hn : 0<n) : Edge n → Edge n
  | .outer i => .inner (col hn (-2*i.val-2))
  | .inner i => .outer (col hn (-2*i.val))
  | .rung i => .rung (col hn (-2*i.val))

def fromTwo (hn : 0<n) (k : Nat) : Edge n → Edge n
  | .outer i => .inner (col hn ((k:Int)*i.val))
  | .inner i => .outer (col hn ((k:Int)*i.val-1))
  | .rung i => .rung (col hn ((k:Int)*i.val))

def checkInverse (f g : Vertex n → Vertex n) :=
  ∀ b : Bool, ∀ i : Fin n, g (f (b,i))=(b,i) ∧ f (g (b,i))=(b,i)

theorem build (hn : 0<n) (k : Nat)
    (h : checkInverse (vertexMap hn (-2)) (vertexMap hn k))
    (a : checkAll hn k 2 (vertexMap hn (-2)) (toTwo hn))
    (b : checkAll hn 2 k (vertexMap hn k) (fromTwo hn k)) : Isomorphic hn k hn 2 := by
  refine ⟨vertexMap hn (-2),vertexMap hn k,fun x => (h x.1 x.2).1,
    fun y => (h y.1 y.2).2, fun x y => ⟨sends a,fun p => ?_⟩⟩
  have q := sends b p
  have inv (z : Vertex n) : vertexMap hn k (vertexMap hn (-2) z)=z := (h z.1 z.2).1
  rw [inv,inv] at q
  exact q

end Relabel

theorem iso73 : Isomorphic (n:=7) (m:=7) (by decide) 3 (by decide) 2 := by
  apply Relabel.build <;> simp only [Relabel.checkInverse,Relabel.checkAll] <;> decide +kernel

theorem iso115 : Isomorphic (n:=11) (m:=11) (by decide) 5 (by decide) 2 := by
  apply Relabel.build <;> simp only [Relabel.checkInverse,Relabel.checkAll] <;> decide +kernel

end GP
