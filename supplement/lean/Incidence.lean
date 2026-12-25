import Petersen
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace GP

variable {n : Nat} (hn : 0<n) (k : Nat) {α : Type} [DecidableEq α]

/-- A degree is the size of an enumeration without repetitions of precisely
the incident edges of the given colour. This definition uses only endpoints. -/
def HasDegree (f : Edge n → α) (x : Vertex n) (c : α) (d : Nat) : Prop :=
  ∃ l : List (Edge n), l.Nodup ∧
    (∀ e, e ∈ l ↔ ((ends hn k e).1=x ∨ (ends hn k e).2=x) ∧ f e=c) ∧ l.length=d

def LocallyIrregular (f : Edge n → α) : Prop :=
  ∀ e d, ¬ (HasDegree hn k f (ends hn k e).1 (f e) d ∧
              HasDegree hn k f (ends hn k e).2 (f e) d)

theorem colVal (i : Fin n) : col hn i.val=i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [valCol,Int.emod_eq_of_lt (by omega) (by omega)]

private theorem shift (i : Fin n) (j s : Int) :
    col hn ((i.val:Int)+s)=col hn j ↔ i=col hn (j-s) := by
  constructor
  · intro h
    have a := congrArg (fun w : Fin n => col hn ((w.val:Int)+(-s))) h
    simp only [colPlus,Int.add_neg_cancel_right,colVal] at a
    exact a
  · intro h
    rw [h,colPlus,Int.sub_add_cancel]

private theorem diff (j s : Int) (hs : 0<s) (ht : s<n) :
    col hn (j-s) ≠ col hn j := by
  intro h
  have a := congrArg (fun w : Fin n => col hn ((w.val:Int)+(s-j))) h
  simp only [colPlus,show j-s+(s-j)=0 by omega,show j+(s-j)=s by omega] at a
  exact distinct hn 0 s (by omega) hs ht a

private theorem three (f : Edge n → α) (x : Vertex n) (c : α) (d : Nat)
    (a b r : Edge n) (hnodup : [a,b,r].Nodup)
    (e : ∀ t, t ∈ [a,b,r] ↔ (ends hn k t).1=x ∨ (ends hn k t).2=x) :
    HasDegree hn k f x c d ↔ count3 c (f a) (f b) (f r) = d := by
  let l := [a,b,r].filter (fun t => decide (f t=c))
  have u : l.Nodup := hnodup.sublist (List.filter_sublist)
  have m (t : Edge n) : t ∈ l ↔ ((ends hn k t).1=x ∨ (ends hn k t).2=x) ∧ f t=c := by
    simp only [l,List.mem_filter,decide_eq_true_eq,e]
  have len : l.length = count3 c (f a) (f b) (f r) := by
    by_cases ha : f a=c <;> by_cases hb : f b=c <;> by_cases hr : f r=c <;>
      simp [l,ha,hb,hr,count3]
  constructor
  · rintro ⟨q,hq,hq',he⟩
    have p : l.Perm q := (List.perm_ext_iff_of_nodup u hq).mpr (fun t => (m t).trans (hq' t).symm)
    exact len.symm.trans (p.length_eq.trans he)
  · intro h
    exact ⟨l,u,m,len.trans h⟩

theorem outerCount (h : 1<n) (f : Edge n → α) (i : Int) (c : α) (d : Nat) :
    HasDegree hn k f (u hn i) c d ↔ outerDeg hn f i c=d := by
  apply three
  · simp [diff hn i 1 (by decide) (by omega)]
  · intro t
    cases t <;> simp [u,v,ends,colVal,shift,or_comm]

theorem innerCount (h : 0<k) (ht : k<n) (f : Edge n → α) (i : Int) (c : α) (d : Nat) :
    HasDegree hn k f (v hn i) c d ↔ innerDeg hn k f i c=d := by
  apply three
  · simp [diff hn i k (by omega) (by omega)]
  · intro t
    cases t <;> simp [u,v,ends,colVal,shift,or_comm]

theorem endpoint_iff (hk : 1≤k) (hk' : 2*k<n) (f : Edge n → α) :
    LocallyIrregular hn k f ↔ LIEC hn k f := by
  have o := outerCount hn k (by omega) f
  have b := innerCount hn k (by omega) (by omega) f
  constructor
  · intro h i
    have a := h (.outer (col hn i))
    have z := h (.inner (col hn i))
    have r := h (.rung (col hn i))
    simp only [ends,u,v,colSelf,colPlus] at a z r
    change ∀ d, ¬(HasDegree hn k f (u hn i) _ d ∧ HasDegree hn k f (u hn (i+1)) _ d) at a
    change ∀ d, ¬(HasDegree hn k f (v hn i) _ d ∧ HasDegree hn k f (v hn (i+k)) _ d) at z
    change ∀ d, ¬(HasDegree hn k f (u hn i) _ d ∧ HasDegree hn k f (v hn i) _ d) at r
    simp only [o,b] at a z r
    exact ⟨fun w => a _ ⟨w,rfl⟩,fun w => z _ ⟨w,rfl⟩,fun w => r _ ⟨w,rfl⟩⟩
  · intro h e d
    cases e with
    | outer i =>
      have u := (h i.val).1
      simp only [colVal] at u
      simp only [ends,o]
      exact fun t => u (t.1.trans t.2.symm)
    | inner i =>
      have u := (h i.val).2.1
      simp only [colVal] at u
      simp only [ends,b]
      exact fun t => u (t.1.trans t.2.symm)
    | rung i =>
      have u := (h i.val).2.2
      simp only [colVal] at u
      simp only [ends,o,b]
      exact fun t => u (t.1.trans t.2.symm)

end GP
