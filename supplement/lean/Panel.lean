import Order
set_option autoImplicit false
namespace GP

abbrev Row := List (Int × Int)
def flipRow (x y z : Int) : Row → Bool → Bool
  | [], b => b
  | (i,j)::l, b => flipRow x y z l (if i*x+j*y ≤ z then !b else b)

def inRow (l : Row) := l.all (fun p => decide (Box 3 p.1 p.2))

structure Band where
  a : Row
  b : Row
  c : Row

def Band.small (t : Band) := inRow t.a && inRow t.b && inRow t.c
def Band.atZ (t : Band) (h : Bool) (x y z : Int) : Cell :=
  ⟨flipRow x y z t.a true,flipRow x y z t.b false,flipRow x y z t.c h⟩

abbrev Wall := Bool → Int → Cell

def fine (f : Wall) (x y : Int) (h : Bool) (z : Int) :=
  Good (f (!h) (z-x)) (f (!h) (z+x)) (f (!h) (z-y)) (f (!h) (z+y)) (f h z) &&
  (if z < -3*x then f h z == ⟨true,false,h⟩ else true) &&
  (if 3*x ≤ z then f h z == ⟨true,false,!h⟩ else true)

structure Tab where
  left : Band
  right : Band

def Tab.get (d : Tab) (h : Bool) : Band := if h then d.right else d.left
def Tab.panel (d : Tab) (x y : Int) : Wall := fun h z => (d.get h).atZ h x y z

def Tab.test (d : Tab) (v : Cone) : Bool :=
  v.cert && d.left.small && d.right.small &&
   scan (-4*v.a-1) (4*v.a+1) (fun w =>
    fine (d.panel v.a v.b) v.a v.b false w && fine (d.panel v.a v.b) v.a v.b true w)

theorem band_move {x y z a b w : Int}
    (hz : ∀ i j, Box 3 i j → (i*x+j*y ≤ z ↔ i*a+j*b ≤ w))
    (t : Band) (ht : t.small=true) (h : Bool) :
    t.atZ h x y z = t.atZ h a b w := by
  have step (l : Row) (e : inRow l=true) (c : Bool) :
      flipRow x y z l c = flipRow a b w l c := by
    induction l generalizing c with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨i,j⟩ := p
      simp only [inRow, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at e
      rw [flipRow,flipRow]
      simp only [hz i j e.1]
      exact ih e.2 _
  simp only [Band.small, Bool.and_eq_true] at ht
  unfold Band.atZ
  rw [step _ ht.1.1,step _ ht.1.2,step _ ht.2]

def Walls (x y : Int) := ∃ f : Wall, ∀ h z, fine f x y h z = true

theorem Tab.sound {x y : Int} (d : Tab) (v : Cone) (h : d.test v=true)
    (hi : v.inside x y) : Walls x y := by
  simp only [Tab.test,Bool.and_eq_true] at h
  refine ⟨d.panel x y,fun o z => ?_⟩
  obtain ⟨w,hl,hu,hz⟩ := transfer h.1.1.1 hi z
  have he := scan_ok h.2 hl hu
  have hg : fine (d.panel v.a v.b) v.a v.b o w = true := by
    cases o
    · exact (Bool.and_eq_true_iff.mp he).1
    · exact (Bool.and_eq_true_iff.mp he).2
  have mov (p : Bool) (i j : Int) (hij : Box 1 i j) :
      d.panel x y p (z+(i*x+j*y)) = d.panel v.a v.b p (w+(i*v.a+j*v.b)) := by
    apply band_move _ (d.get p) (by cases p; exact h.1.1.2; exact h.1.2)
    intro l m h3
    have ht := hz (l-i) (m-j) (by unfold Box at *;omega)
    simp only [Int.sub_mul] at ht
    omega
  have m0 := mov o 0 0 (by decide)
  have m1 := mov (!o) (-1) 0 (by decide)
  have m2 := mov (!o) 1 0 (by decide)
  have m3 := mov (!o) 0 (-1) (by decide)
  have m4 := mov (!o) 0 1 (by decide)
  have left := hz (-3) 0 (by decide)
  have right := hz 3 0 (by decide)
  simp only [Int.zero_mul,Int.one_mul,Int.neg_mul,Int.add_zero,Int.zero_add] at m0 m1 m2 m3 m4 left right
  unfold fine at hg ⊢
  simp only [Int.sub_eq_add_neg, m0,m1,m2,m3,m4] at hg ⊢
  simp only [show (z < -3*x) = (w < -3*v.a) by apply propext; omega,
      show (3*x ≤ z) = (3*v.a ≤ w) by apply propext;omega]
  exact hg
end GP
