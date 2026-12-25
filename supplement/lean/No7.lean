import Normalize
set_option autoImplicit false
set_option linter.unusedVariables false
namespace GP.Refute.D7
/-- Certificate of contradiction. The variables for column i have indices
3*i+1 (outer), 3*i+2 (inner), 3*i+3 (spoke). Each m is one local constraint.
Each res lemma derives a conflict by Boolean elimination from earlier facts. -/
structure Model (v : Nat → Bool) : Prop where
  m0 : Diff (v 19) (v 3) (v 4) (v 6)
  m1 : Diff (v 17) (v 3) (v 8) (v 9)
  m2 : Diff (v 19) (v 1) (v 17) (v 2)
  m3 : Diff (v 1) (v 6) (v 7) (v 9)
  m4 : Diff (v 20) (v 6) (v 11) (v 12)
  m5 : Diff (v 1) (v 4) (v 20) (v 5)
  m6 : Diff (v 4) (v 9) (v 10) (v 12)
  m7 : Diff (v 2) (v 9) (v 14) (v 15)
  m8 : Diff (v 4) (v 7) (v 2) (v 8)
  m9 : Diff (v 7) (v 12) (v 13) (v 15)
  m10 : Diff (v 5) (v 12) (v 17) (v 18)
  m11 : Diff (v 7) (v 10) (v 5) (v 11)
  m12 : Diff (v 10) (v 15) (v 16) (v 18)
  m13 : Diff (v 8) (v 15) (v 20) (v 21)
  m14 : Diff (v 10) (v 13) (v 8) (v 14)
  m15 : Diff (v 13) (v 18) (v 19) (v 21)
  m16 : Diff (v 11) (v 18) (v 2) (v 3)
  m17 : Diff (v 13) (v 16) (v 11) (v 17)
  m18 : Diff (v 16) (v 21) (v 1) (v 3)
  m19 : Diff (v 14) (v 21) (v 5) (v 6)
  m20 : Diff (v 16) (v 19) (v 14) (v 20)
  e1 : v 1=false
  e19 : v 19=false
  e3 : v 3=false
private theorem bad0 {a b c d : Bool} (h : Diff a b c d) : a=false → b=false → c=false → d=false → False := by
  rintro rfl rfl rfl rfl
  exact h rfl
private theorem bad1 {a b c d : Bool} (h : Diff a b c d) : a=false → b=true → c=false → d=true → False := by
  rintro rfl rfl rfl rfl
  exact h rfl
private theorem bad2 {a b c d : Bool} (h : Diff a b c d) : a=false → b=true → c=true → d=false → False := by
  rintro rfl rfl rfl rfl
  exact h rfl
private theorem bad3 {a b c d : Bool} (h : Diff a b c d) : a=true → b=false → c=false → d=true → False := by
  rintro rfl rfl rfl rfl
  exact h rfl
private theorem bad4 {a b c d : Bool} (h : Diff a b c d) : a=true → b=false → c=true → d=false → False := by
  rintro rfl rfl rfl rfl
  exact h rfl
private theorem bad5 {a b c d : Bool} (h : Diff a b c d) : a=true → b=true → c=true → d=true → False := by
  rintro rfl rfl rfl rfl
  exact h rfl
private theorem res129 {v : Nat → Bool} (h : Model v) (y0 : v 15=false) (y1 : v 18=false) (y2 : v 21=false) (y3 : v 20=false) : False :=
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y2 h.e1 h.e3)
  let b10 : v 10=false := forceF (fun u => bad4 h.m12 u y0 b16 y1)
  let b13 : v 13=true := forceT (fun u => bad0 h.m15 u y1 h.e19 y2)
  let b8 : v 8=true := forceT (fun u => bad0 h.m13 u y0 y3 y2)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y3)
  bad2 h.m14 b10 b13 b8 b14
private theorem res130 {v : Nat → Bool} (h : Model v) (y0 : v 5=false) (y1 : v 2=true) (y2 : v 8=true) (y3 : v 9=true) (y4 : v 20=false) (y5 : v 21=false) : False :=
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y5 h.e1 h.e3)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y4)
  let b4 : v 4=true := forceT (fun u => bad0 h.m5 h.e1 u y4 y0)
  let b7 : v 7=false := forceF (fun u => bad5 h.m8 b4 u y1 y2)
  let b6 : v 6=false := forceF (fun u => bad1 h.m3 h.e1 u b7 y3)
  bad0 h.m19 b14 y5 y0 b6
private theorem res131 {v : Nat → Bool} (h : Model v) (y0 : v 11=false) (y1 : v 8=true) (y2 : v 20=false) (y3 : v 21=false) (y4 : v 18=false) : False :=
  let b2 : v 2=true := forceT (fun u => bad0 h.m16 y0 y4 u h.e3)
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y3 h.e1 h.e3)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y2)
  let b15 : v 15=true := forceT (fun u => res129 h u y4 y3 y2)
  let b9 : v 9=true := forceT (fun u => bad3 h.m7 b2 u b14 b15)
  let b5 : v 5=true := forceT (fun u => res130 h u b2 y1 b9 y2 y3)
  let b4 : v 4=false := forceF (fun u => bad1 h.m5 h.e1 u y2 b5)
  let b10 : v 10=true := forceT (fun u => bad2 h.m12 u b15 b16 y4)
  let b12 : v 12=true := forceT (fun u => bad2 h.m6 b4 b9 b10 u)
  let b13 : v 13=true := forceT (fun u => bad0 h.m15 u y4 h.e19 y3)
  let b7 : v 7=false := forceF (fun u => bad5 h.m9 u b12 b13 b15)
  bad2 h.m11 b7 b10 b5 y0
private theorem res132 {v : Nat → Bool} (h : Model v) (y0 : v 11=true) (y1 : v 18=false) (y2 : v 16=true) (y3 : v 13=true) : False :=
  let b17 : v 17=false := forceF (fun u => bad5 h.m17 y3 y2 y0 u)
  let b2 : v 2=false := forceF (fun u => bad4 h.m16 y0 y1 u h.e3)
  bad0 h.m2 h.e19 h.e1 b17 b2
private theorem res133 {v : Nat → Bool} (h : Model v) (y0 : v 5=true) (y1 : v 2=true) (y2 : v 8=false) (y3 : v 20=false) (y4 : v 10=true) (y5 : v 11=false) : False :=
  let b4 : v 4=false := forceF (fun u => bad1 h.m5 h.e1 u y3 y0)
  let b7 : v 7=false := forceF (fun u => bad2 h.m8 b4 u y1 y2)
  bad2 h.m11 b7 y4 y0 y5
private theorem res134 {v : Nat → Bool} (h : Model v) (y0 : v 18=false) (y1 : v 20=false) (y2 : v 21=false) : False :=
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y2 h.e1 h.e3)
  let b13 : v 13=true := forceT (fun u => bad0 h.m15 u y0 h.e19 y2)
  let b11 : v 11=false := forceF (fun u => res132 h u y0 b16 b13)
  let b2 : v 2=true := forceT (fun u => bad0 h.m16 b11 y0 u h.e3)
  let b8 : v 8=false := forceF (fun u => res131 h b11 u y1 y2 y0)
  let b15 : v 15=true := forceT (fun u => res129 h u y0 y2 y1)
  let b10 : v 10=true := forceT (fun u => bad2 h.m12 u b15 b16 y0)
  let b5 : v 5=false := forceF (fun u => res133 h u b2 b8 y1 b10 b11)
  let b4 : v 4=true := forceT (fun u => bad0 h.m5 h.e1 u y1 b5)
  let b7 : v 7=true := forceT (fun u => bad4 h.m8 b4 u b2 b8)
  let b12 : v 12=false := forceF (fun u => bad5 h.m9 b7 u b13 b15)
  let b17 : v 17=true := forceT (fun u => bad0 h.m10 b5 b12 u y0)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y1)
  let b9 : v 9=true := forceT (fun u => bad3 h.m7 b2 u b14 b15)
  bad3 h.m1 b17 h.e3 b8 b9
private theorem res135 {v : Nat → Bool} (h : Model v) (y0 : v 5=false) (y1 : v 9=true) (y2 : v 10=false) (y3 : v 11=true) (y4 : v 14=false) (y5 : v 21=false) : False :=
  let b6 : v 6=true := forceT (fun u => bad0 h.m19 y4 y5 y0 u)
  let b7 : v 7=false := forceF (fun u => bad3 h.m11 u y2 y0 y3)
  bad1 h.m3 h.e1 b6 b7 y1
private theorem res136 {v : Nat → Bool} (h : Model v) (y0 : v 8=false) (y1 : v 2=true) (y2 : v 21=false) (y3 : v 20=false) : False :=
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y2 h.e1 h.e3)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y3)
  let b15 : v 15=true := forceT (fun u => bad0 h.m13 y0 u y3 y2)
  let b9 : v 9=true := forceT (fun u => bad3 h.m7 y1 u b14 b15)
  let b18 : v 18=true := forceT (fun u => res134 h u y3 y2)
  let b10 : v 10=false := forceF (fun u => bad5 h.m12 u b15 b16 b18)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 y1 h.e3)
  let b5 : v 5=true := forceT (fun u => res135 h u b9 b10 b11 b14 y2)
  let b4 : v 4=false := forceF (fun u => bad1 h.m5 h.e1 u y3 b5)
  let b12 : v 12=false := forceF (fun u => bad1 h.m6 b4 b9 b10 u)
  let b13 : v 13=true := forceT (fun u => bad0 h.m14 b10 u y0 b14)
  let b17 : v 17=false := forceF (fun u => bad5 h.m17 b13 b16 b11 u)
  bad3 h.m10 b5 b12 b17 b18
private theorem res137 {v : Nat → Bool} (h : Model v) (y0 : v 5=true) (y1 : v 11=true) (y2 : v 16=true) (y3 : v 18=true) (y4 : v 8=true) (y5 : v 20=false) : False :=
  let b4 : v 4=false := forceF (fun u => bad1 h.m5 h.e1 u y5 y0)
  let b6 : v 6=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 b4 u)
  let b12 : v 12=true := forceT (fun u => bad2 h.m4 y5 b6 y1 u)
  let b17 : v 17=false := forceF (fun u => bad5 h.m10 y0 b12 u y3)
  let b13 : v 13=true := forceT (fun u => bad2 h.m17 u y2 y1 b17)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 y2 h.e19 u y5)
  let b10 : v 10=true := forceT (fun u => bad2 h.m14 u b13 y4 b14)
  let b7 : v 7=false := forceF (fun u => bad5 h.m11 u b10 y0 y1)
  let b15 : v 15=false := forceF (fun u => bad5 h.m12 b10 u y2 y3)
  bad2 h.m9 b7 b12 b13 b15
private theorem res138 {v : Nat → Bool} (h : Model v) (y0 : v 2=true) (y1 : v 20=false) (y2 : v 21=false) : False :=
  let b18 : v 18=true := forceT (fun u => res134 h u y1 y2)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 y0 h.e3)
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y2 h.e1 h.e3)
  let b8 : v 8=true := forceT (fun u => res136 h u y0 y2 y1)
  let b5 : v 5=false := forceF (fun u => res137 h u b11 b16 b18 b8 y1)
  let b4 : v 4=true := forceT (fun u => bad0 h.m5 h.e1 u y1 b5)
  let b7 : v 7=false := forceF (fun u => bad5 h.m8 b4 u y0 b8)
  let b10 : v 10=false := forceF (fun u => bad1 h.m11 b7 u b5 b11)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y1)
  let b13 : v 13=false := forceF (fun u => bad2 h.m14 b10 u b8 b14)
  let b17 : v 17=true := forceT (fun u => bad2 h.m17 b13 b16 b11 u)
  let b9 : v 9=false := forceF (fun u => res130 h b5 y0 b8 u y1 y2)
  bad4 h.m1 b17 h.e3 b8 b9
private theorem res140 {v : Nat → Bool} (h : Model v) (y0 : v 8=false) (y1 : v 13=false) (y2 : v 20=false) (y3 : v 21=false) : False :=
  let b15 : v 15=true := forceT (fun u => bad0 h.m13 y0 u y2 y3)
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y3 h.e1 h.e3)
  let b18 : v 18=true := forceT (fun u => bad0 h.m15 y1 u h.e19 y3)
  let b10 : v 10=false := forceF (fun u => bad5 h.m12 u b15 b16 b18)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y2)
  bad0 h.m14 b10 y1 y0 b14
private theorem res141 {v : Nat → Bool} (h : Model v) (y0 : v 11=true) (y1 : v 20=false) (y2 : v 21=false) : False :=
  let b2 : v 2=false := forceF (fun u => res138 h u y1 y2)
  let b17 : v 17=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 u b2)
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y2 h.e1 h.e3)
  let b13 : v 13=false := forceF (fun u => bad5 h.m17 u b16 y0 b17)
  let b8 : v 8=true := forceT (fun u => res140 h u b13 y1 y2)
  let b9 : v 9=true := forceT (fun u => bad4 h.m1 b17 h.e3 b8 u)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y1)
  let b10 : v 10=false := forceF (fun u => bad4 h.m14 u b13 b8 b14)
  let b5 : v 5=true := forceT (fun u => res135 h u b9 b10 y0 b14 y2)
  let b18 : v 18=true := forceT (fun u => res134 h u y1 y2)
  res137 h b5 y0 b16 b18 b8 y1
private theorem res143 {v : Nat → Bool} (h : Model v) (y0 : v 6=false) (y1 : v 20=false) (y2 : v 21=false) : False :=
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y2 h.e1 h.e3)
  let b4 : v 4=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 u y0)
  let b5 : v 5=false := forceF (fun u => bad1 h.m5 h.e1 b4 y1 u)
  let b14 : v 14=true := forceT (fun u => bad0 h.m19 u y2 b5 y0)
  bad4 h.m20 b16 h.e19 b14 y1
private theorem res144 {v : Nat → Bool} (h : Model v) (y0 : v 8=true) (y1 : v 4=false) (y2 : v 2=false) (y3 : v 6=true) : False :=
  let b7 : v 7=false := forceF (fun u => bad1 h.m8 y1 u y2 y0)
  let b17 : v 17=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 u y2)
  let b9 : v 9=true := forceT (fun u => bad4 h.m1 b17 h.e3 y0 u)
  bad1 h.m3 h.e1 y3 b7 b9
private theorem res145 {v : Nat → Bool} (h : Model v) (y0 : v 4=false) (y1 : v 20=false) (y2 : v 21=false) : False :=
  let b2 : v 2=false := forceF (fun u => res138 h u y1 y2)
  let b6 : v 6=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 y0 u)
  let b8 : v 8=false := forceF (fun u => res144 h u y0 b2 b6)
  let b7 : v 7=true := forceT (fun u => bad0 h.m8 y0 u b2 b8)
  let b5 : v 5=true := forceT (fun u => bad0 h.m5 h.e1 y0 y1 u)
  let b11 : v 11=false := forceF (fun u => res141 h u y1 y2)
  let b10 : v 10=true := forceT (fun u => bad4 h.m11 b7 u b5 b11)
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y2 h.e1 h.e3)
  let b18 : v 18=true := forceT (fun u => res134 h u y1 y2)
  let b15 : v 15=false := forceF (fun u => bad5 h.m12 b10 u b16 b18)
  bad0 h.m13 b8 b15 y1 y2
private theorem res146 {v : Nat → Bool} (h : Model v) (y0 : v 8=false) (y1 : v 20=false) (y2 : v 21=false) : False :=
  let b6 : v 6=true := forceT (fun u => res143 h u y1 y2)
  let b2 : v 2=false := forceF (fun u => res136 h y0 u y2 y1)
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y2 h.e1 h.e3)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y1)
  let b15 : v 15=true := forceT (fun u => bad0 h.m13 y0 u y1 y2)
  let b9 : v 9=false := forceF (fun u => bad1 h.m7 b2 u b14 b15)
  let b7 : v 7=false := forceF (fun u => bad2 h.m3 h.e1 b6 u b9)
  let b18 : v 18=true := forceT (fun u => res134 h u y1 y2)
  let b10 : v 10=false := forceF (fun u => bad5 h.m12 u b15 b16 b18)
  let b4 : v 4=true := forceT (fun u => res145 h u y1 y2)
  let b5 : v 5=false := forceF (fun u => bad1 h.m5 h.e1 b4 y1 u)
  let b11 : v 11=false := forceF (fun u => res141 h u y1 y2)
  bad0 h.m11 b7 b10 b5 b11
private theorem res147 {v : Nat → Bool} (h : Model v) (y0 : v 20=false) (y1 : v 21=false) : False :=
  let b4 : v 4=true := forceT (fun u => res145 h u y0 y1)
  let b2 : v 2=false := forceF (fun u => res138 h u y0 y1)
  let b8 : v 8=true := forceT (fun u => res146 h u y0 y1)
  let b7 : v 7=true := forceT (fun u => bad3 h.m8 b4 u b2 b8)
  let b6 : v 6=true := forceT (fun u => res143 h u y0 y1)
  let b11 : v 11=false := forceF (fun u => res141 h u y0 y1)
  let b12 : v 12=false := forceF (fun u => bad1 h.m4 y0 b6 b11 u)
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y1 h.e1 h.e3)
  let b17 : v 17=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 u b2)
  let b13 : v 13=true := forceT (fun u => bad1 h.m17 u b16 b11 b17)
  let b9 : v 9=true := forceT (fun u => bad4 h.m1 b17 h.e3 b8 u)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u y0)
  let b15 : v 15=false := forceF (fun u => bad1 h.m7 b2 b9 b14 u)
  bad4 h.m9 b7 b12 b13 b15
private theorem res148 {v : Nat → Bool} (h : Model v) (y0 : v 11=false) (y1 : v 7=true) (y2 : v 8=true) (y3 : v 14=true) (y4 : v 5=true) (y5 : v 16=true) (y6 : v 17=true) : False :=
  let b10 : v 10=true := forceT (fun u => bad4 h.m11 y1 u y4 y0)
  let b13 : v 13=false := forceF (fun u => bad5 h.m14 b10 u y2 y3)
  bad1 h.m17 b13 y5 y0 y6
private theorem res149 {v : Nat → Bool} (h : Model v) (y0 : v 6=true) (y1 : v 8=true) (y2 : v 17=true) (y3 : v 21=false) : False :=
  let b9 : v 9=true := forceT (fun u => bad4 h.m1 y2 h.e3 y1 u)
  let b7 : v 7=true := forceT (fun u => bad1 h.m3 h.e1 y0 u b9)
  let b20 : v 20=true := forceT (fun u => res147 h u y3)
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y3 h.e1 h.e3)
  let b14 : v 14=true := forceT (fun u => bad3 h.m20 b16 h.e19 u b20)
  let b5 : v 5=true := forceT (fun u => bad3 h.m19 b14 y3 u y0)
  let b11 : v 11=true := forceT (fun u => res148 h u b7 y1 b14 b5 b16 y2)
  let b12 : v 12=false := forceF (fun u => bad5 h.m4 b20 y0 b11 u)
  let b15 : v 15=true := forceT (fun u => bad4 h.m13 y1 u b20 y3)
  let b13 : v 13=true := forceT (fun u => bad3 h.m9 b7 b12 u b15)
  bad5 h.m17 b13 b16 b11 y2
private theorem res150 {v : Nat → Bool} (h : Model v) (y0 : v 6=false) (y1 : v 21=false) : False :=
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y1 h.e1 h.e3)
  let b4 : v 4=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 u y0)
  let b20 : v 20=true := forceT (fun u => res143 h y0 u y1)
  let b5 : v 5=true := forceT (fun u => bad2 h.m5 h.e1 b4 b20 u)
  let b14 : v 14=false := forceF (fun u => bad4 h.m19 u y1 b5 y0)
  bad3 h.m20 b16 h.e19 b14 b20
private theorem res151 {v : Nat → Bool} (h : Model v) (y0 : v 11=true) (y1 : v 7=false) (y2 : v 15=false) (y3 : v 20=true) (y4 : v 6=true) (y5 : v 16=true) (y6 : v 17=true) : False :=
  let b12 : v 12=false := forceF (fun u => bad5 h.m4 y3 y4 y0 u)
  let b13 : v 13=true := forceT (fun u => bad0 h.m9 y1 b12 u y2)
  bad5 h.m17 b13 y5 y0 y6
private theorem res152 {v : Nat → Bool} (h : Model v) (y0 : v 17=true) (y1 : v 21=false) : False :=
  let b6 : v 6=true := forceT (fun u => res150 h u y1)
  let b8 : v 8=false := forceF (fun u => res149 h b6 u y0 y1)
  let b9 : v 9=false := forceF (fun u => bad3 h.m1 y0 h.e3 b8 u)
  let b7 : v 7=false := forceF (fun u => bad2 h.m3 h.e1 b6 u b9)
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y1 h.e1 h.e3)
  let b20 : v 20=true := forceT (fun u => res147 h u y1)
  let b14 : v 14=true := forceT (fun u => bad3 h.m20 b16 h.e19 u b20)
  let b5 : v 5=true := forceT (fun u => bad3 h.m19 b14 y1 u b6)
  let b15 : v 15=false := forceF (fun u => bad2 h.m13 b8 u b20 y1)
  let b11 : v 11=false := forceF (fun u => res151 h u b7 b15 b20 b6 b16 y0)
  let b10 : v 10=false := forceF (fun u => bad2 h.m11 b7 u b5 b11)
  let b13 : v 13=false := forceF (fun u => bad1 h.m14 b10 u b8 b14)
  bad1 h.m17 b13 b16 b11 y0
private theorem res153 {v : Nat → Bool} (h : Model v) (y0 : v 15=false) (y1 : v 18=false) (y2 : v 21=false) : False :=
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y2 h.e1 h.e3)
  let b10 : v 10=false := forceF (fun u => bad4 h.m12 u y0 b16 y1)
  let b13 : v 13=true := forceT (fun u => bad0 h.m15 u y1 h.e19 y2)
  let b20 : v 20=true := forceT (fun u => res129 h y0 y1 y2 u)
  let b8 : v 8=false := forceF (fun u => bad4 h.m13 u y0 b20 y2)
  let b14 : v 14=false := forceF (fun u => bad1 h.m14 b10 b13 b8 u)
  bad3 h.m20 b16 h.e19 b14 b20
private theorem res154 {v : Nat → Bool} (h : Model v) (y0 : v 18=false) (y1 : v 21=false) : False :=
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y1 h.e1 h.e3)
  let b15 : v 15=true := forceT (fun u => res153 h u y0 y1)
  let b10 : v 10=true := forceT (fun u => bad2 h.m12 u b15 b16 y0)
  let b13 : v 13=true := forceT (fun u => bad0 h.m15 u y0 h.e19 y1)
  let b20 : v 20=true := forceT (fun u => res134 h y0 u y1)
  let b8 : v 8=true := forceT (fun u => bad2 h.m13 u b15 b20 y1)
  let b14 : v 14=false := forceF (fun u => bad5 h.m14 b10 b13 b8 u)
  bad3 h.m20 b16 h.e19 b14 b20
private theorem res155 {v : Nat → Bool} (h : Model v) (y0 : v 21=false) : False :=
  let b16 : v 16=true := forceT (fun u => bad0 h.m18 u y0 h.e1 h.e3)
  let b20 : v 20=true := forceT (fun u => res147 h u y0)
  let b14 : v 14=true := forceT (fun u => bad3 h.m20 b16 h.e19 u b20)
  let b6 : v 6=true := forceT (fun u => res150 h u y0)
  let b18 : v 18=true := forceT (fun u => res154 h u y0)
  let b17 : v 17=false := forceF (fun u => res152 h u y0)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 b17 u)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 b2 h.e3)
  let b12 : v 12=false := forceF (fun u => bad5 h.m4 b20 b6 b11 u)
  let b5 : v 5=false := forceF (fun u => bad3 h.m10 u b12 b17 b18)
  bad3 h.m19 b14 y0 b5 b6
private theorem res156 {v : Nat → Bool} (h : Model v) (y0 : v 15=true) (y1 : v 13=true) (y2 : v 16=true) (y3 : v 20=true) : False :=
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b8 : v 8=false := forceF (fun u => bad5 h.m13 u y0 y3 b21)
  let b14 : v 14=true := forceT (fun u => bad3 h.m20 y2 h.e19 u y3)
  let b10 : v 10=true := forceT (fun u => bad1 h.m14 u y1 b8 b14)
  let b18 : v 18=true := forceT (fun u => bad3 h.m15 y1 u h.e19 b21)
  bad5 h.m12 b10 y0 y2 b18
private theorem res157 {v : Nat → Bool} (h : Model v) (y0 : v 17=false) (y1 : v 4=false) (y2 : v 10=true) (y3 : v 8=false) (y4 : v 5=false) (y5 : v 18=true) : False :=
  let b6 : v 6=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 y1 u)
  let b9 : v 9=true := forceT (fun u => bad0 h.m1 y0 h.e3 y3 u)
  let b7 : v 7=true := forceT (fun u => bad1 h.m3 h.e1 b6 u b9)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y0 u)
  bad2 h.m8 y1 b7 b2 y3
private theorem res158 {v : Nat → Bool} (h : Model v) (y0 : v 6=true) (y1 : v 8=false) (y2 : v 14=true) (y3 : v 15=false) (y4 : v 10=true) (y5 : v 18=true) (y6 : v 20=true) : False :=
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b5 : v 5=false := forceF (fun u => bad5 h.m19 y2 b21 u y0)
  let b4 : v 4=false := forceF (fun u => bad2 h.m5 h.e1 u y6 b5)
  let b17 : v 17=true := forceT (fun u => res157 h u b4 y4 y1 b5 y5)
  let b9 : v 9=false := forceF (fun u => bad3 h.m1 b17 h.e3 y1 u)
  let b7 : v 7=false := forceF (fun u => bad2 h.m3 h.e1 y0 u b9)
  let b2 : v 2=false := forceF (fun u => bad4 h.m7 u b9 y2 y3)
  bad0 h.m8 b4 b7 b2 y1
private theorem res159 {v : Nat → Bool} (h : Model v) (y0 : v 17=true) (y1 : v 10=true) (y2 : v 4=true) (y3 : v 18=true) (y4 : v 5=true) (y5 : v 8=false) : False :=
  let b9 : v 9=false := forceF (fun u => bad3 h.m1 y0 h.e3 y5 u)
  let b12 : v 12=true := forceT (fun u => bad4 h.m6 y2 b9 y1 u)
  bad5 h.m10 y4 b12 y0 y3
private theorem res160 {v : Nat → Bool} (h : Model v) (y0 : v 8=false) (y1 : v 15=false) (y2 : v 14=true) (y3 : v 20=true) (y4 : v 13=true) : False :=
  let b10 : v 10=true := forceT (fun u => bad1 h.m14 u y4 y0 y2)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b18 : v 18=true := forceT (fun u => bad3 h.m15 y4 u h.e19 b21)
  let b6 : v 6=false := forceF (fun u => res158 h u y0 y2 y1 b10 b18 y3)
  let b4 : v 4=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 u b6)
  let b5 : v 5=true := forceT (fun u => bad2 h.m5 h.e1 b4 y3 u)
  let b17 : v 17=false := forceF (fun u => res159 h u b10 b4 b18 b5 y0)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 b17 u)
  let b7 : v 7=true := forceT (fun u => bad4 h.m8 b4 u b2 y0)
  let b9 : v 9=true := forceT (fun u => bad0 h.m1 b17 h.e3 y0 u)
  let b12 : v 12=false := forceF (fun u => bad5 h.m6 b4 b9 b10 u)
  bad4 h.m9 b7 b12 y4 y1
private theorem res161 {v : Nat → Bool} (h : Model v) (y0 : v 5=true) (y1 : v 17=false) (y2 : v 13=true) (y3 : v 15=false) (y4 : v 8=true) (y5 : v 14=true) : False :=
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b6 : v 6=false := forceF (fun u => bad5 h.m19 y5 b21 y0 u)
  let b4 : v 4=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 u b6)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y1 u)
  let b7 : v 7=false := forceF (fun u => bad5 h.m8 b4 u b2 y4)
  let b20 : v 20=true := forceT (fun u => bad3 h.m13 y4 y3 u b21)
  let b18 : v 18=true := forceT (fun u => bad3 h.m15 y2 u h.e19 b21)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 b2 h.e3)
  let b12 : v 12=true := forceT (fun u => bad4 h.m4 b20 b6 b11 u)
  bad2 h.m9 b7 b12 y2 y3
private theorem res162 {v : Nat → Bool} (h : Model v) (y0 : v 17=false) (y1 : v 13=true) (y2 : v 20=true) (y3 : v 15=false) (y4 : v 14=true) : False :=
  let b8 : v 8=true := forceT (fun u => res160 h u y3 y4 y2 y1)
  let b5 : v 5=false := forceF (fun u => res161 h u y0 y1 y3 b8 y4)
  let b4 : v 4=false := forceF (fun u => bad2 h.m5 h.e1 u y2 b5)
  let b6 : v 6=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 b4 u)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y0 u)
  let b9 : v 9=true := forceT (fun u => bad4 h.m7 b2 u y4 y3)
  let b7 : v 7=true := forceT (fun u => bad1 h.m3 h.e1 b6 u b9)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b18 : v 18=true := forceT (fun u => bad3 h.m15 y1 u h.e19 b21)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 b2 h.e3)
  let b12 : v 12=false := forceF (fun u => bad5 h.m4 y2 b6 b11 u)
  bad4 h.m9 b7 b12 y1 y3
private theorem res163 {v : Nat → Bool} (h : Model v) (y0 : v 13=true) (y1 : v 16=true) (y2 : v 20=true) : False :=
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b18 : v 18=true := forceT (fun u => bad3 h.m15 y0 u h.e19 b21)
  let b15 : v 15=false := forceF (fun u => res156 h u y0 y1 y2)
  let b14 : v 14=true := forceT (fun u => bad3 h.m20 y1 h.e19 u y2)
  let b17 : v 17=true := forceT (fun u => res162 h u y0 y2 b15 b14)
  let b8 : v 8=true := forceT (fun u => res160 h u b15 b14 y2 y0)
  let b9 : v 9=true := forceT (fun u => bad4 h.m1 b17 h.e3 b8 u)
  let b2 : v 2=true := forceT (fun u => bad2 h.m7 u b9 b14 b15)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 b2 h.e3)
  bad5 h.m17 y0 y1 b11 b17
private theorem res164 {v : Nat → Bool} (h : Model v) (y0 : v 8=true) (y1 : v 2=false) (y2 : v 14=true) (y3 : v 17=true) (y4 : v 20=true) : False :=
  let b9 : v 9=true := forceT (fun u => bad4 h.m1 y3 h.e3 y0 u)
  let b15 : v 15=true := forceT (fun u => bad2 h.m7 y1 b9 y2 u)
  let b21 : v 21=false := forceF (fun u => bad5 h.m13 y0 b15 y4 u)
  let b6 : v 6=false := forceF (fun u => res149 h u y0 y3 b21)
  res150 h b6 b21
private theorem res165 {v : Nat → Bool} (h : Model v) (y0 : v 5=false) (y1 : v 10=false) (y2 : v 9=false) (y3 : v 18=false) (y4 : v 17=true) (y5 : v 20=true) : False :=
  let b4 : v 4=false := forceF (fun u => bad2 h.m5 h.e1 u y5 y0)
  let b12 : v 12=true := forceT (fun u => bad0 h.m6 b4 y2 y1 u)
  bad2 h.m10 y0 b12 y4 y3
private theorem res166 {v : Nat → Bool} (h : Model v) (y0 : v 17=true) (y1 : v 16=true) (y2 : v 20=true) : False :=
  let b14 : v 14=true := forceT (fun u => bad3 h.m20 y1 h.e19 u y2)
  let b21 : v 21=true := forceT (fun u => res152 h y0 u)
  let b13 : v 13=false := forceF (fun u => res163 h u y1 y2)
  let b11 : v 11=true := forceT (fun u => bad1 h.m17 b13 y1 u y0)
  let b18 : v 18=false := forceF (fun u => bad1 h.m15 b13 u h.e19 b21)
  let b2 : v 2=false := forceF (fun u => bad4 h.m16 b11 b18 u h.e3)
  let b8 : v 8=false := forceF (fun u => res164 h u b2 b14 y0 y2)
  let b10 : v 10=false := forceF (fun u => bad3 h.m14 u b13 b8 b14)
  let b9 : v 9=false := forceF (fun u => bad3 h.m1 y0 h.e3 b8 u)
  let b5 : v 5=true := forceT (fun u => res165 h u b10 b9 b18 y0 y2)
  let b6 : v 6=false := forceF (fun u => bad5 h.m19 b14 b21 b5 u)
  let b4 : v 4=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 u b6)
  let b12 : v 12=true := forceT (fun u => bad4 h.m10 b5 u y0 b18)
  bad3 h.m6 b4 b9 b10 b12
private theorem res167 {v : Nat → Bool} (h : Model v) (y0 : v 9=false) (y1 : v 17=false) (y2 : v 20=true) (y3 : v 14=true) : False :=
  let b8 : v 8=true := forceT (fun u => bad0 h.m1 y1 h.e3 u y0)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y1 u)
  let b15 : v 15=true := forceT (fun u => bad4 h.m7 b2 y0 y3 u)
  let b21 : v 21=false := forceF (fun u => bad5 h.m13 b8 b15 y2 u)
  res155 h b21
private theorem res168 {v : Nat → Bool} (h : Model v) (y0 : v 5=true) (y1 : v 13=false) (y2 : v 15=false) (y3 : v 20=true) (y4 : v 11=false) (y5 : v 10=false) (y6 : v 14=true) : False :=
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b6 : v 6=false := forceF (fun u => bad5 h.m19 y6 b21 y0 u)
  let b7 : v 7=false := forceF (fun u => bad4 h.m11 u y5 y0 y4)
  let b12 : v 12=true := forceT (fun u => bad0 h.m9 b7 u y1 y2)
  bad3 h.m4 y3 b6 y4 b12
private theorem res169 {v : Nat → Bool} (h : Model v) (y0 : v 16=true) (y1 : v 20=true) : False :=
  let b13 : v 13=false := forceF (fun u => res163 h u y0 y1)
  let b17 : v 17=false := forceF (fun u => res166 h u y0 y1)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 b17 u)
  let b14 : v 14=true := forceT (fun u => bad3 h.m20 y0 h.e19 u y1)
  let b9 : v 9=true := forceT (fun u => res167 h u b17 y1 b14)
  let b15 : v 15=false := forceF (fun u => bad5 h.m7 b2 b9 b14 u)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b18 : v 18=false := forceF (fun u => bad1 h.m15 b13 u h.e19 b21)
  let b11 : v 11=false := forceF (fun u => bad4 h.m16 u b18 b2 h.e3)
  let b10 : v 10=false := forceF (fun u => bad4 h.m12 u b15 y0 b18)
  let b5 : v 5=false := forceF (fun u => res168 h u b13 b15 y1 b11 b10 b14)
  let b4 : v 4=false := forceF (fun u => bad2 h.m5 h.e1 u y1 b5)
  let b12 : v 12=false := forceF (fun u => bad1 h.m6 b4 b9 b10 u)
  bad0 h.m10 b5 b12 b17 b18
private theorem res170 {v : Nat → Bool} (h : Model v) (y0 : v 17=false) (y1 : v 14=true) (y2 : v 20=true) : False :=
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y0 u)
  let b9 : v 9=true := forceT (fun u => res167 h u y0 y2 y1)
  let b15 : v 15=false := forceF (fun u => bad5 h.m7 b2 b9 y1 u)
  let b13 : v 13=false := forceF (fun u => res162 h y0 u y2 b15 y1)
  let b16 : v 16=false := forceF (fun u => res169 h u y2)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b18 : v 18=false := forceF (fun u => bad1 h.m15 b13 u h.e19 b21)
  let b11 : v 11=false := forceF (fun u => bad4 h.m16 u b18 b2 h.e3)
  bad0 h.m17 b13 b16 b11 y0
private theorem res171 {v : Nat → Bool} (h : Model v) (y0 : v 5=false) (y1 : v 10=true) (y2 : v 9=true) (y3 : v 17=true) (y4 : v 18=false) (y5 : v 20=true) : False :=
  let b4 : v 4=false := forceF (fun u => bad2 h.m5 h.e1 u y5 y0)
  let b12 : v 12=true := forceT (fun u => bad2 h.m6 b4 y2 y1 u)
  bad2 h.m10 y0 b12 y3 y4
private theorem res172 {v : Nat → Bool} (h : Model v) (y0 : v 18=false) (y1 : v 9=true) (y2 : v 14=true) (y3 : v 20=true) (y4 : v 15=false) : False :=
  let b21 : v 21=true := forceT (fun u => res153 h y4 y0 u)
  let b16 : v 16=false := forceF (fun u => res169 h u y3)
  let b10 : v 10=true := forceT (fun u => bad0 h.m12 u y4 b16 y0)
  let b17 : v 17=true := forceT (fun u => res170 h u y2 y3)
  let b5 : v 5=true := forceT (fun u => res171 h u b10 y1 b17 y0 y3)
  let b6 : v 6=false := forceF (fun u => bad5 h.m19 y2 b21 b5 u)
  let b2 : v 2=true := forceT (fun u => bad2 h.m7 u y1 y2 y4)
  let b11 : v 11=false := forceF (fun u => bad4 h.m16 u y0 b2 h.e3)
  let b12 : v 12=true := forceT (fun u => bad4 h.m10 b5 u b17 y0)
  bad3 h.m4 y3 b6 b11 b12
private theorem res173 {v : Nat → Bool} (h : Model v) (y0 : v 5=true) (y1 : v 11=true) (y2 : v 20=true) (y3 : v 18=true) (y4 : v 14=true) : False :=
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b6 : v 6=false := forceF (fun u => bad5 h.m19 y4 b21 y0 u)
  let b17 : v 17=true := forceT (fun u => res170 h u y4 y2)
  let b12 : v 12=false := forceF (fun u => bad5 h.m10 y0 u b17 y3)
  bad4 h.m4 y2 b6 y1 b12
private theorem res174 {v : Nat → Bool} (h : Model v) (y0 : v 9=true) (y1 : v 15=false) (y2 : v 14=true) (y3 : v 20=true) : False :=
  let b18 : v 18=true := forceT (fun u => res172 h u y0 y2 y3 y1)
  let b2 : v 2=true := forceT (fun u => bad2 h.m7 u y0 y2 y1)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 b2 h.e3)
  let b5 : v 5=false := forceF (fun u => res173 h u b11 y3 b18 y2)
  let b4 : v 4=false := forceF (fun u => bad2 h.m5 h.e1 u y3 b5)
  let b6 : v 6=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 b4 u)
  let b16 : v 16=false := forceF (fun u => res169 h u y3)
  let b10 : v 10=false := forceF (fun u => bad3 h.m12 u y1 b16 b18)
  let b12 : v 12=false := forceF (fun u => bad1 h.m6 b4 y0 b10 u)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b13 : v 13=true := forceT (fun u => bad1 h.m15 u b18 h.e19 b21)
  let b7 : v 7=false := forceF (fun u => bad4 h.m9 u b12 b13 y1)
  bad1 h.m3 h.e1 b6 b7 y0
private theorem res175 {v : Nat → Bool} (h : Model v) (y0 : v 15=false) (y1 : v 14=true) (y2 : v 20=true) : False :=
  let b17 : v 17=true := forceT (fun u => res170 h u y1 y2)
  let b9 : v 9=false := forceF (fun u => res174 h u y0 y1 y2)
  let b8 : v 8=false := forceF (fun u => bad4 h.m1 b17 h.e3 u b9)
  let b13 : v 13=false := forceF (fun u => res160 h b8 y0 y1 y2 u)
  let b10 : v 10=false := forceF (fun u => bad3 h.m14 u b13 b8 y1)
  let b16 : v 16=false := forceF (fun u => res169 h u y2)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b18 : v 18=false := forceF (fun u => bad1 h.m15 b13 u h.e19 b21)
  bad0 h.m12 b10 y0 b16 b18
private theorem res176 {v : Nat → Bool} (h : Model v) (y0 : v 18=false) (y1 : v 14=true) (y2 : v 20=true) : False :=
  let b21 : v 21=true := forceT (fun u => res154 h y0 u)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u y0 h.e19 b21)
  let b15 : v 15=true := forceT (fun u => res175 h u y1 y2)
  let b8 : v 8=false := forceF (fun u => bad5 h.m13 u b15 y2 b21)
  let b10 : v 10=false := forceF (fun u => bad3 h.m14 u b13 b8 y1)
  let b17 : v 17=true := forceT (fun u => res170 h u y1 y2)
  let b9 : v 9=false := forceF (fun u => bad3 h.m1 b17 h.e3 b8 u)
  let b5 : v 5=true := forceT (fun u => res165 h u b10 b9 y0 b17 y2)
  let b6 : v 6=false := forceF (fun u => bad5 h.m19 y1 b21 b5 u)
  let b4 : v 4=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 u b6)
  let b12 : v 12=true := forceT (fun u => bad4 h.m10 b5 u b17 y0)
  bad3 h.m6 b4 b9 b10 b12
private theorem res177 {v : Nat → Bool} (h : Model v) (y0 : v 14=true) (y1 : v 20=true) : False :=
  let b15 : v 15=true := forceT (fun u => res175 h u y0 y1)
  let b16 : v 16=false := forceF (fun u => res169 h u y1)
  let b18 : v 18=true := forceT (fun u => res176 h u y0 y1)
  let b10 : v 10=true := forceT (fun u => bad1 h.m12 u b15 b16 b18)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b8 : v 8=false := forceF (fun u => bad5 h.m13 u b15 y1 b21)
  let b13 : v 13=true := forceT (fun u => bad3 h.m14 b10 u b8 y0)
  let b17 : v 17=true := forceT (fun u => res170 h u y0 y1)
  let b11 : v 11=true := forceT (fun u => bad3 h.m17 b13 b16 u b17)
  let b5 : v 5=false := forceF (fun u => res173 h u b11 y1 b18 y0)
  let b4 : v 4=false := forceF (fun u => bad2 h.m5 h.e1 u y1 b5)
  let b6 : v 6=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 b4 u)
  let b7 : v 7=true := forceT (fun u => bad1 h.m11 u b10 b5 b11)
  let b9 : v 9=false := forceF (fun u => bad3 h.m1 b17 h.e3 b8 u)
  bad2 h.m3 h.e1 b6 b7 b9
private theorem res178 {v : Nat → Bool} (h : Model v) (y0 : v 5=false) (y1 : v 20=true) : False :=
  let b14 : v 14=false := forceF (fun u => res177 h u y1)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b4 : v 4=false := forceF (fun u => bad2 h.m5 h.e1 u y1 y0)
  let b6 : v 6=true := forceT (fun u => bad0 h.m0 h.e19 h.e3 b4 u)
  bad1 h.m19 b14 b21 y0 b6
private theorem res179 {v : Nat → Bool} (h : Model v) (y0 : v 4=false) (y1 : v 12=false) (y2 : v 18=true) (y3 : v 14=false) (y4 : v 9=false) (y5 : v 16=false) (y6 : v 7=false) (y7 : v 8=false) : False :=
  let b2 : v 2=true := forceT (fun u => bad0 h.m8 y0 y6 u y7)
  let b10 : v 10=true := forceT (fun u => bad0 h.m6 y0 y4 u y1)
  let b15 : v 15=true := forceT (fun u => bad3 h.m12 b10 u y5 y2)
  bad3 h.m7 b2 y4 y3 b15
private theorem res180 {v : Nat → Bool} (h : Model v) (y0 : v 17=true) (y1 : v 9=false) (y2 : v 18=true) (y3 : v 14=false) (y4 : v 16=false) (y5 : v 5=true) : False :=
  let b12 : v 12=false := forceF (fun u => bad5 h.m10 y5 u y0 y2)
  let b21 : v 21=true := forceT (fun u => bad0 h.m18 y4 u h.e1 h.e3)
  let b6 : v 6=true := forceT (fun u => bad2 h.m19 y3 b21 y5 u)
  let b7 : v 7=false := forceF (fun u => bad2 h.m3 h.e1 b6 u y1)
  let b8 : v 8=false := forceF (fun u => bad4 h.m1 y0 h.e3 u y1)
  let b4 : v 4=true := forceT (fun u => res179 h u b12 y2 y3 y1 y4 b7 b8)
  let b2 : v 2=false := forceF (fun u => bad4 h.m8 b4 b7 u b8)
  let b10 : v 10=false := forceF (fun u => bad4 h.m6 b4 y1 u b12)
  let b15 : v 15=false := forceF (fun u => bad1 h.m12 b10 u y4 y2)
  bad0 h.m7 b2 y1 y3 b15
private theorem res181 {v : Nat → Bool} (h : Model v) (y0 : v 17=false) (y1 : v 18=true) (y2 : v 16=false) : False :=
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y0 u)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u y1 b2 h.e3)
  let b13 : v 13=false := forceF (fun u => bad4 h.m17 u y2 b11 y0)
  let b21 : v 21=true := forceT (fun u => bad0 h.m18 y2 u h.e1 h.e3)
  bad1 h.m15 b13 y1 h.e19 b21
private theorem res182 {v : Nat → Bool} (h : Model v) (y0 : v 18=true) (y1 : v 20=true) : False :=
  let b14 : v 14=false := forceF (fun u => res177 h u y1)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b5 : v 5=true := forceT (fun u => res178 h u y1)
  let b6 : v 6=true := forceT (fun u => bad2 h.m19 b14 b21 b5 u)
  let b16 : v 16=false := forceF (fun u => res169 h u y1)
  let b17 : v 17=true := forceT (fun u => res181 h u y0 b16)
  let b9 : v 9=true := forceT (fun u => res180 h b17 u y0 b14 b16 b5)
  let b7 : v 7=true := forceT (fun u => bad1 h.m3 h.e1 b6 u b9)
  let b13 : v 13=true := forceT (fun u => bad1 h.m15 u y0 h.e19 b21)
  let b11 : v 11=true := forceT (fun u => bad3 h.m17 b13 b16 u b17)
  let b10 : v 10=false := forceF (fun u => bad5 h.m11 b7 u b5 b11)
  let b12 : v 12=false := forceF (fun u => bad5 h.m10 b5 u b17 y0)
  let b15 : v 15=true := forceT (fun u => bad4 h.m9 b7 b12 b13 u)
  bad1 h.m12 b10 b15 b16 y0
private theorem res183 {v : Nat → Bool} (h : Model v) (y0 : v 9=true) (y1 : v 11=false) (y2 : v 5=true) (y3 : v 14=false) (y4 : v 13=false) (y5 : v 17=true) : False :=
  let b16 : v 16=false := forceF (fun u => bad1 h.m17 y4 u y1 y5)
  let b21 : v 21=true := forceT (fun u => bad0 h.m18 b16 u h.e1 h.e3)
  let b6 : v 6=true := forceT (fun u => bad2 h.m19 y3 b21 y2 u)
  let b7 : v 7=true := forceT (fun u => bad1 h.m3 h.e1 b6 u y0)
  let b8 : v 8=true := forceT (fun u => bad3 h.m1 y5 h.e3 u y0)
  let b10 : v 10=false := forceF (fun u => bad4 h.m14 u y4 b8 y3)
  bad4 h.m11 b7 b10 y2 y1
private theorem res184 {v : Nat → Bool} (h : Model v) (y0 : v 17=true) (y1 : v 20=true) : False :=
  let b14 : v 14=false := forceF (fun u => res177 h u y1)
  let b21 : v 21=true := forceT (fun u => res152 h y0 u)
  let b5 : v 5=true := forceT (fun u => res178 h u y1)
  let b6 : v 6=true := forceT (fun u => bad2 h.m19 b14 b21 b5 u)
  let b18 : v 18=false := forceF (fun u => res182 h u y1)
  let b12 : v 12=true := forceT (fun u => bad4 h.m10 b5 u y0 b18)
  let b11 : v 11=false := forceF (fun u => bad5 h.m4 y1 b6 u b12)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u b18 h.e19 b21)
  let b9 : v 9=false := forceF (fun u => res183 h u b11 b5 b14 b13 y0)
  let b7 : v 7=false := forceF (fun u => bad2 h.m3 h.e1 b6 u b9)
  let b10 : v 10=false := forceF (fun u => bad2 h.m11 b7 u b5 b11)
  let b2 : v 2=true := forceT (fun u => bad0 h.m16 b11 b18 u h.e3)
  let b15 : v 15=false := forceF (fun u => bad3 h.m7 b2 b9 b14 u)
  let b16 : v 16=false := forceF (fun u => res166 h y0 u y1)
  bad0 h.m12 b10 b15 b16 b18
private theorem res185 {v : Nat → Bool} (h : Model v) (y0 : v 20=true) : False :=
  let b18 : v 18=false := forceF (fun u => res182 h u y0)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u b18 h.e19 b21)
  let b16 : v 16=false := forceF (fun u => res169 h u y0)
  let b17 : v 17=false := forceF (fun u => res184 h u y0)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 b17 u)
  let b11 : v 11=false := forceF (fun u => bad4 h.m16 u b18 b2 h.e3)
  bad0 h.m17 b13 b16 b11 b17
private theorem res186 {v : Nat → Bool} (h : Model v) (y0 : v 9=false) (y1 : v 14=false) (y2 : v 17=false) : False :=
  let b8 : v 8=true := forceT (fun u => bad0 h.m1 y2 h.e3 u y0)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y2 u)
  let b15 : v 15=false := forceF (fun u => bad3 h.m7 b2 y0 y1 u)
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  bad3 h.m13 b8 b15 b20 b21
private theorem res187 {v : Nat → Bool} (h : Model v) (y0 : v 8=true) (y1 : v 16=true) (y2 : v 18=false) : False :=
  let b20 : v 20=false := forceF (fun u => res169 h y1 u)
  let b21 : v 21=true := forceT (fun u => res154 h y2 u)
  let b15 : v 15=true := forceT (fun u => bad3 h.m13 y0 u b20 b21)
  let b10 : v 10=true := forceT (fun u => bad2 h.m12 u b15 y1 y2)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u y2 h.e19 b21)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 y1 h.e19 u b20)
  bad4 h.m14 b10 b13 y0 b14
private theorem res188 {v : Nat → Bool} (h : Model v) (y0 : v 18=false) (y1 : v 17=false) : False :=
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y1 u)
  let b21 : v 21=true := forceT (fun u => res154 h y0 u)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u y0 h.e19 b21)
  let b11 : v 11=false := forceF (fun u => bad4 h.m16 u y0 b2 h.e3)
  let b16 : v 16=true := forceT (fun u => bad0 h.m17 b13 u b11 y1)
  let b8 : v 8=false := forceF (fun u => res187 h u b16 y0)
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u b20)
  let b10 : v 10=true := forceT (fun u => bad0 h.m14 u b13 b8 b14)
  let b5 : v 5=false := forceF (fun u => res133 h u b2 b8 b20 b10 b11)
  let b4 : v 4=true := forceT (fun u => bad0 h.m5 h.e1 u b20 b5)
  let b9 : v 9=true := forceT (fun u => res186 h u b14 y1)
  let b12 : v 12=false := forceF (fun u => bad5 h.m6 b4 b9 b10 u)
  bad0 h.m10 b5 b12 y1 y0
private theorem res189 {v : Nat → Bool} (h : Model v) (y0 : v 5=true) (y1 : v 10=true) (y2 : v 9=true) (y3 : v 11=true) (y4 : v 14=false) : False :=
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b7 : v 7=false := forceF (fun u => bad5 h.m11 u y1 y0 y3)
  let b6 : v 6=false := forceF (fun u => bad1 h.m3 h.e1 u b7 y2)
  bad2 h.m19 y4 b21 y0 b6
private theorem res190 {v : Nat → Bool} (h : Model v) (y0 : v 10=true) (y1 : v 15=false) (y2 : v 17=false) : False :=
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b18 : v 18=true := forceT (fun u => res188 h u y2)
  let b16 : v 16=true := forceT (fun u => bad3 h.m12 y0 y1 u b18)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u b20)
  let b9 : v 9=true := forceT (fun u => res186 h u b14 y2)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y2 u)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 b2 h.e3)
  let b5 : v 5=false := forceF (fun u => res189 h u y0 b9 b11 b14)
  let b4 : v 4=true := forceT (fun u => bad0 h.m5 h.e1 u b20 b5)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b8 : v 8=false := forceF (fun u => bad3 h.m13 u y1 b20 b21)
  let b7 : v 7=true := forceT (fun u => bad4 h.m8 b4 u b2 b8)
  let b12 : v 12=false := forceF (fun u => bad5 h.m6 b4 b9 y0 u)
  let b13 : v 13=true := forceT (fun u => bad1 h.m15 u b18 h.e19 b21)
  bad4 h.m9 b7 b12 b13 y1
private theorem res191 {v : Nat → Bool} (h : Model v) (y0 : v 5=false) (y1 : v 8=false) (y2 : v 2=true) (y3 : v 10=false) (y4 : v 11=true) : False :=
  let b20 : v 20=false := forceF (fun u => res178 h y0 u)
  let b4 : v 4=true := forceT (fun u => bad0 h.m5 h.e1 u b20 y0)
  let b7 : v 7=false := forceF (fun u => bad3 h.m11 u y3 y0 y4)
  bad4 h.m8 b4 b7 y2 y1
private theorem res192 {v : Nat → Bool} (h : Model v) (y0 : v 8=false) (y1 : v 17=false) : False :=
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y1 u)
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b15 : v 15=false := forceF (fun u => bad1 h.m13 y0 u b20 b21)
  let b10 : v 10=false := forceF (fun u => res190 h u b15 y1)
  let b18 : v 18=true := forceT (fun u => res188 h u y1)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 b2 h.e3)
  let b5 : v 5=true := forceT (fun u => res191 h u y0 b2 b10 b11)
  let b4 : v 4=false := forceF (fun u => bad1 h.m5 h.e1 u b20 b5)
  let b9 : v 9=true := forceT (fun u => bad0 h.m1 y1 h.e3 y0 u)
  let b12 : v 12=false := forceF (fun u => bad1 h.m6 b4 b9 b10 u)
  bad3 h.m10 b5 b12 y1 b18
private theorem res193 {v : Nat → Bool} (h : Model v) (y0 : v 17=false) : False :=
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b18 : v 18=true := forceT (fun u => res188 h u y0)
  let b2 : v 2=true := forceT (fun u => bad0 h.m2 h.e19 h.e1 y0 u)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u b18 b2 h.e3)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b13 : v 13=true := forceT (fun u => bad1 h.m15 u b18 h.e19 b21)
  let b16 : v 16=true := forceT (fun u => bad4 h.m17 b13 u b11 y0)
  let b8 : v 8=true := forceT (fun u => res192 h u y0)
  let b5 : v 5=false := forceF (fun u => res137 h u b11 b16 b18 b8 b20)
  let b4 : v 4=true := forceT (fun u => bad0 h.m5 h.e1 u b20 b5)
  let b7 : v 7=false := forceF (fun u => bad5 h.m8 b4 u b2 b8)
  let b10 : v 10=false := forceF (fun u => bad1 h.m11 b7 u b5 b11)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u b20)
  bad2 h.m14 b10 b13 b8 b14
private theorem res194 {v : Nat → Bool} (h : Model v) (y0 : v 18=true) (y1 : v 8=true) (y2 : v 10=true) : False :=
  let b20 : v 20=false := forceF (fun u => res182 h y0 u)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b15 : v 15=true := forceT (fun u => bad3 h.m13 y1 u b20 b21)
  let b16 : v 16=false := forceF (fun u => bad5 h.m12 y2 b15 u y0)
  let b13 : v 13=true := forceT (fun u => bad1 h.m15 u y0 h.e19 b21)
  let b14 : v 14=false := forceF (fun u => bad5 h.m14 y2 b13 y1 u)
  bad0 h.m20 b16 h.e19 b14 b20
private theorem res195 {v : Nat → Bool} (h : Model v) (y0 : v 5=false) (y1 : v 15=true) (y2 : v 10=true) (y3 : v 11=true) (y4 : v 18=false) : False :=
  let b7 : v 7=true := forceT (fun u => bad1 h.m11 u y2 y0 y3)
  let b17 : v 17=true := forceT (fun u => res188 h y4 u)
  let b12 : v 12=false := forceF (fun u => bad2 h.m10 y0 u b17 y4)
  let b21 : v 21=true := forceT (fun u => res154 h y4 u)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u y4 h.e19 b21)
  bad3 h.m9 b7 b12 b13 y1
private theorem res196 {v : Nat → Bool} (h : Model v) (y0 : v 8=true) (y1 : v 10=true) : False :=
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b15 : v 15=true := forceT (fun u => bad3 h.m13 y0 u b20 b21)
  let b18 : v 18=false := forceF (fun u => res194 h u y0 y1)
  let b17 : v 17=true := forceT (fun u => res193 h u)
  let b9 : v 9=true := forceT (fun u => bad4 h.m1 b17 h.e3 y0 u)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u b18 h.e19 b21)
  let b14 : v 14=true := forceT (fun u => bad4 h.m14 y1 b13 y0 u)
  let b2 : v 2=false := forceF (fun u => bad5 h.m7 u b9 b14 b15)
  let b11 : v 11=true := forceT (fun u => bad0 h.m16 u b18 b2 h.e3)
  let b5 : v 5=true := forceT (fun u => res195 h u b15 y1 b11 b18)
  let b4 : v 4=false := forceF (fun u => bad1 h.m5 h.e1 u b20 b5)
  let b7 : v 7=false := forceF (fun u => bad1 h.m8 b4 u b2 y0)
  let b12 : v 12=true := forceT (fun u => bad2 h.m6 b4 b9 y1 u)
  bad1 h.m9 b7 b12 b13 b15
private theorem res197 {v : Nat → Bool} (h : Model v) (y0 : v 18=false) (y1 : v 10=true) : False :=
  let b8 : v 8=false := forceF (fun u => res196 h u y1)
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b21 : v 21=true := forceT (fun u => res154 h y0 u)
  let b15 : v 15=false := forceF (fun u => bad1 h.m13 b8 u b20 b21)
  let b16 : v 16=false := forceF (fun u => bad4 h.m12 y1 b15 u y0)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u y0 h.e19 b21)
  let b14 : v 14=false := forceF (fun u => bad3 h.m14 y1 b13 b8 u)
  bad0 h.m20 b16 h.e19 b14 b20
private theorem res198 {v : Nat → Bool} (h : Model v) (y0 : v 10=true) : False :=
  let b18 : v 18=true := forceT (fun u => res197 h u y0)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b13 : v 13=true := forceT (fun u => bad1 h.m15 u b18 h.e19 b21)
  let b8 : v 8=false := forceF (fun u => res196 h u y0)
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b15 : v 15=false := forceF (fun u => bad1 h.m13 b8 u b20 b21)
  let b16 : v 16=true := forceT (fun u => bad3 h.m12 y0 b15 u b18)
  let b17 : v 17=true := forceT (fun u => res193 h u)
  let b11 : v 11=false := forceF (fun u => bad5 h.m17 b13 b16 u b17)
  let b9 : v 9=false := forceF (fun u => bad3 h.m1 b17 h.e3 b8 u)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u b20)
  let b2 : v 2=true := forceT (fun u => bad0 h.m7 u b9 b14 b15)
  bad2 h.m16 b11 b18 b2 h.e3
private theorem res199 {v : Nat → Bool} (h : Model v) (y0 : v 15=false) (y1 : v 18=true) : False :=
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b13 : v 13=true := forceT (fun u => bad1 h.m15 u y1 h.e19 b21)
  let b10 : v 10=false := forceF (fun u => res198 h u)
  let b20 : v 20=false := forceF (fun u => res182 h y1 u)
  let b8 : v 8=false := forceF (fun u => bad3 h.m13 u y0 b20 b21)
  let b14 : v 14=false := forceF (fun u => bad1 h.m14 b10 b13 b8 u)
  let b16 : v 16=true := forceT (fun u => bad0 h.m20 u h.e19 b14 b20)
  let b17 : v 17=true := forceT (fun u => res193 h u)
  let b9 : v 9=false := forceF (fun u => bad3 h.m1 b17 h.e3 b8 u)
  let b2 : v 2=true := forceT (fun u => bad0 h.m7 u b9 b14 y0)
  let b11 : v 11=true := forceT (fun u => bad2 h.m16 u y1 b2 h.e3)
  bad5 h.m17 b13 b16 b11 b17
private theorem res200 {v : Nat → Bool} (h : Model v) (y0 : v 18=true) : False :=
  let b10 : v 10=false := forceF (fun u => res198 h u)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b13 : v 13=true := forceT (fun u => bad1 h.m15 u y0 h.e19 b21)
  let b15 : v 15=true := forceT (fun u => res199 h u y0)
  let b20 : v 20=false := forceF (fun u => res182 h y0 u)
  let b8 : v 8=true := forceT (fun u => bad1 h.m13 u b15 b20 b21)
  let b16 : v 16=true := forceT (fun u => bad1 h.m12 b10 b15 u y0)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u b20)
  bad2 h.m14 b10 b13 b8 b14
private theorem res201 {v : Nat → Bool} (h : Model v) (y0 : v 5=true) (y1 : v 14=true) : False :=
  let b20 : v 20=false := forceF (fun u => res177 h y1 u)
  let b4 : v 4=false := forceF (fun u => bad1 h.m5 h.e1 u b20 y0)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b6 : v 6=false := forceF (fun u => bad5 h.m19 y1 b21 y0 u)
  bad0 h.m0 h.e19 h.e3 b4 b6
private theorem res202 {v : Nat → Bool} (h : Model v) (y0 : v 15=true) : False :=
  let b10 : v 10=false := forceF (fun u => res198 h u)
  let b18 : v 18=false := forceF (fun u => res200 h u)
  let b16 : v 16=false := forceF (fun u => bad2 h.m12 b10 y0 u b18)
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b14 : v 14=true := forceT (fun u => bad0 h.m20 b16 h.e19 u b20)
  let b5 : v 5=false := forceF (fun u => res201 h u b14)
  let b4 : v 4=true := forceT (fun u => bad0 h.m5 h.e1 u b20 b5)
  let b17 : v 17=true := forceT (fun u => res193 h u)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b8 : v 8=true := forceT (fun u => bad1 h.m13 u y0 b20 b21)
  let b9 : v 9=true := forceT (fun u => bad4 h.m1 b17 h.e3 b8 u)
  let b2 : v 2=false := forceF (fun u => bad5 h.m7 u b9 b14 y0)
  let b7 : v 7=true := forceT (fun u => bad3 h.m8 b4 u b2 b8)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u b18 h.e19 b21)
  let b12 : v 12=true := forceT (fun u => bad3 h.m9 b7 u b13 y0)
  bad2 h.m10 b5 b12 b17 b18
private theorem res203 {v : Nat → Bool} (h : Model v) : False :=
  let b10 : v 10=false := forceF (fun u => res198 h u)
  let b18 : v 18=false := forceF (fun u => res200 h u)
  let b21 : v 21=true := forceT (fun u => res155 h u)
  let b13 : v 13=false := forceF (fun u => bad3 h.m15 u b18 h.e19 b21)
  let b15 : v 15=false := forceF (fun u => res202 h u)
  let b20 : v 20=false := forceF (fun u => res185 h u)
  let b8 : v 8=false := forceF (fun u => bad3 h.m13 u b15 b20 b21)
  let b16 : v 16=true := forceT (fun u => bad0 h.m12 b10 b15 u b18)
  let b14 : v 14=false := forceF (fun u => bad4 h.m20 b16 h.e19 u b20)
  bad0 h.m14 b10 b13 b8 b14
theorem impossible : ¬ Paint 7 1 2 := by
  intro hp
  obtain ⟨f,p,g,fa,fb,fc⟩ := normal (by decide) hp
  let v : Nat → Bool := fun i =>
    let u := f (((i-1)/3:Nat) : Int)
    match (i-1)%3 with
    | 0 => u.a
    | 1 => u.b
    | _ => u.c
  apply res203 (v:=v)
  constructor
  · have a := (g 0).1.1
    rw [← p.wrap (0-1)] at a
    exact a
  · have a := (g 0).1.2
    rw [← p.wrap (0-2)] at a
    exact a
  · have a := (g 0).2
    rw [← p.wrap (0-1), ← p.wrap (0-2)] at a
    exact a
  · have a := (g 1).1.1
    exact a
  · have a := (g 1).1.2
    rw [← p.wrap (1-2)] at a
    exact a
  · have a := (g 1).2
    rw [← p.wrap (1-2)] at a
    exact a
  · have a := (g 2).1.1
    exact a
  · have a := (g 2).1.2
    exact a
  · have a := (g 2).2
    exact a
  · have a := (g 3).1.1
    exact a
  · have a := (g 3).1.2
    exact a
  · have a := (g 3).2
    exact a
  · have a := (g 4).1.1
    exact a
  · have a := (g 4).1.2
    exact a
  · have a := (g 4).2
    exact a
  · have a := (g 5).1.1
    exact a
  · have a := (g 5).1.2
    rw [← p.wrap (5+2)] at a
    exact a
  · have a := (g 5).2
    exact a
  · have a := (g 6).1.1
    rw [← p.wrap (6+1)] at a
    exact a
  · have a := (g 6).1.2
    rw [← p.wrap (6+2)] at a
    exact a
  · have a := (g 6).2
    exact a
  · exact fb
  · exact fa
  · exact fc
end GP.Refute.D7
