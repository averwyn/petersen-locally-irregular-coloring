import Std
set_option autoImplicit false
set_option linter.unusedVariables false
namespace GP

/-- One column. a and b are the forward edges, c the spoke. -/
structure Cell where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Repr

def cell (z : Nat) : Cell := ⟨z.testBit 2, z.testBit 1, z.testBit 0⟩

def Good (l r u v m : Cell) : Bool :=
  (l.a.toNat + m.c.toNat != r.a.toNat + r.c.toNat) &&
  (u.b.toNat + m.c.toNat != v.b.toNat + v.c.toNat) &&
  (l.a.toNat + m.a.toNat != u.b.toNat + m.b.toNat)

def Period {α : Type} (n : Int) (f : Int → α) := ∀ i, f (i+n) = f i

def Paint (n s t : Int) : Prop :=
  ∃ f : Int → Cell, Period n f ∧
  ∀ i, Good (f (i-s)) (f (i+s)) (f (i-t)) (f (i+t)) (f i) = true

theorem Period.mult {α : Type} {f : Int → α} {n : Int} (h : Period n f) (i d : Int) :
    f (i+d*n) = f i := by
  have aux (j : Int) (k : Nat) : f (j+(k:Int)*n) = f j := by
    induction k with
    | zero => simp
    | succ k ih =>
       rw [show j + (↑(k+1) : Int)*n = (j+k*n)+n by push_cast; grind, h, ih]
  cases d with
  | ofNat k => exact aux i k
  | negSucc k =>
    have hh := aux (i+Int.negSucc k*n) (k+1)
    rw [show i+Int.negSucc k*n + ((k+1:Nat):Int)*n = i by
      have hn : Int.negSucc k = -((k+1:Nat):Int) := rfl
      rw [hn]; grind] at hh
    exact hh.symm

theorem Period.wrap {α : Type} {f : Int → α} {n : Int} (h : Period n f) (i : Int) :
    f (i%n) = f i := by
  have hh := h.mult (i%n) (i/n)
  rw [Int.add_comm, Int.ediv_mul_add_emod] at hh
  exact hh.symm

theorem Paint.pull {n s t : Int} (g : Paint n s t) {m a b : Int}
    (j l d e : Int) (hn : m*j = l*n) (ha : a*j = s+d*n) (hb : b*j = t+e*n) :
    Paint m a b := by
  obtain ⟨f,h,hf⟩ := g
  refine ⟨fun i => f (i*j), ?_, ?_⟩
  · intro i
    change f ((i+m)*j) = f (i*j)
    rw [Int.add_mul,hn,h.mult]
  · intro i
    dsimp only
    rw [show (i-a)*j=i*j-s+(-d)*n by grind, show (i+a)*j=i*j+s+d*n by grind,
        show (i-b)*j=i*j-t+(-e)*n by grind, show (i+b)*j=i*j+t+e*n by grind,
        h.mult,h.mult,h.mult,h.mult]
    exact hf (i*j)

theorem Paint.swap {n s t : Int} (g : Paint n s t) : Paint n t s := by
  obtain ⟨f,h,hf⟩ := g
  refine ⟨fun i => ⟨(f i).b,(f i).a,(f i).c⟩, fun i => by simp only [h i], ?_⟩
  intro i
  have hh := hf i
  simp only [Good,Bool.and_eq_true,bne_iff_ne] at *
  exact ⟨⟨hh.1.2,hh.1.1⟩,Ne.symm hh.2⟩

theorem Paint.rev {n s t : Int} (g : Paint n s t) : Paint n (-s) t := by
  obtain ⟨f,h,hf⟩ := g
  refine ⟨fun i => ⟨(f (i-s)).a,(f i).b,(f i).c⟩, ?_, ?_⟩
  · intro i
    simp only [show i+n-s=i-s+n by omega,h (i-s),h i]
  · intro i
    have hh := hf i
    have hh' := hf (i-s)
    simp only [Good,Bool.and_eq_true,bne_iff_ne] at hh hh' ⊢
    rw [show i- -s-s=i by omega,show i+ -s=i-s by omega]
    rw [show i-s+s=i by omega] at hh'
    refine ⟨⟨Ne.symm hh'.1.1,hh.1.2⟩,?_⟩
    rw [Nat.add_comm]
    exact hh.2

theorem Paint.revR {n s t : Int} (g : Paint n s t) : Paint n s (-t) :=
  g.swap.rev.swap

end GP
