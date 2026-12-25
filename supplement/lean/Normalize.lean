import Base
set_option autoImplicit false
namespace GP
namespace Refute

def Diff (a b c d : Bool) : Prop := a.toNat+b.toNat ≠ c.toNat+d.toNat

theorem diffFlip (x a b c d : Bool) (h : Diff a b c d) :
    Diff (a ^^ x) (b ^^ x) (c ^^ x) (d ^^ x) := by
  revert x a b c d
  unfold Diff
  decide +kernel

theorem step {a b c d e : Bool} (h : Diff a c d e) (h1 : ¬(a=c ∧ b=c)) (h2 : ¬(b=e ∧ d=e)) :
    a.toNat+b.toNat+c.toNat + (b.toNat+d.toNat+e.toNat) = 3 := by
  revert a b c d e
  unfold Diff
  decide +kernel

def System (f : Int → Cell) (i : Int) : Prop :=
    (Diff (f (i-1)).a (f i).c (f (i+1)).a (f (i+1)).c ∧
    Diff (f (i-2)).b (f i).c (f (i+2)).b (f (i+2)).c) ∧
    Diff (f (i-1)).a (f i).a (f (i-2)).b (f i).b

/-- On an odd outer circuit one vertex has all three incident edges the
same colour: otherwise degrees would alternate between 1 and 2. -/
theorem normal {n : Int} (hn : n=7 ∨ n=11) (h : Paint n 1 2) :
    ∃ f : Int → Cell, Period n f ∧ (∀ i, System f i) ∧
       (f (n-1)).a=false ∧ (f 0).a=false ∧ (f 0).c=false := by
  obtain ⟨g,p,hg⟩ := h
  have u (i : Int) : System g i := by
    simpa only [System,Diff,Good,Bool.and_eq_true,bne_iff_ne] using hg i
  have hit : ∃ i, (g (i-1)).a=(g i).c ∧ (g i).a=(g i).c := by
    apply Classical.byContradiction
    intro he
    have non (i : Int) := fun a => he (Exists.intro i a)
    let d (i : Int) := (g (i-1)).a.toNat+(g i).a.toNat+(g i).c.toNat
    have recu (i : Int) : d i+d (i+1) = 3 := by
      have h' := non (i+1)
      rw [Int.add_sub_cancel] at h'
      simp only [d,Int.add_sub_cancel]
      exact step (u i).1.1 (non i) h'
    have pd : d n = d 0 := by
      unfold d
      rw [show n-1=0-1+n by omega,p,show g n=g 0 by simpa using p 0]
    have r0 : d 0+d 1=3 := recu 0
    have r1 : d 1+d 2=3 := recu 1
    have r2 : d 2+d 3=3 := recu 2
    have r3 : d 3+d 4=3 := recu 3
    have r4 : d 4+d 5=3 := recu 4
    have r5 : d 5+d 6=3 := recu 5
    have r6 : d 6+d 7=3 := recu 6
    have r7 : d 7+d 8=3 := recu 7
    have r8 : d 8+d 9=3 := recu 8
    have r9 : d 9+d 10=3 := recu 9
    have r10 : d 10+d 11=3 := recu 10
    rcases hn with h7|h11
    · rw [h7] at pd; omega
    · rw [h11] at pd; omega
  obtain ⟨i,ha,hb⟩ := hit
  let t := (g i).c
  let v := fun z : Cell => (⟨z.a ^^ t,z.b ^^ t,z.c ^^ t⟩ : Cell)
  refine ⟨fun j => v (g (j+i)),?_,?_,?_,?_,?_⟩
  · intro j
    simp only [show j+n+i=j+i+n by omega,p (j+i)]
  · intro j
    simp only [System, v,show j-1+i=j+i-1 by omega,show j+1+i=j+i+1 by omega,
      show j-2+i=j+i-2 by omega,show j+2+i=j+i+2 by omega]
    have y := u (j+i)
    exact ⟨⟨diffFlip _ _ _ _ _ y.1.1,diffFlip _ _ _ _ _ y.1.2⟩,diffFlip _ _ _ _ _ y.2⟩
  · simp [v,t,show n-1+i=i-1+n by omega,p (i-1),ha]
  · simp [v,t,hb]
  · simp [v,t]

theorem forceT {b : Bool} (h : b=false → False) : b=true := by cases b <;> simp_all
theorem forceF {b : Bool} (h : b=true → False) : b=false := by cases b <;> simp_all

end Refute
end GP
