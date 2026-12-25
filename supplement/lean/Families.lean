import Board
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace GP

def shape121 : Shape := ⟨1,2,0,1,2⟩
theorem checked121_8 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+8)) 1 2 := by
  have g := Shape.pump (s:=shape121) (D:=4) (H:=8) (p:=2884) (u:=11815748)
    (by unfold Shape.Bounds shape121; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape121] using g
theorem checked121_9 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+9)) 1 2 := by
  have g := Shape.pump (s:=shape121) (D:=4) (H:=9) (p:=2884) (u:=94915396)
    (by unfold Shape.Bounds shape121; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape121] using g
theorem checked121_14 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+14)) 1 2 := by
  have g := Shape.pump (s:=shape121) (D:=4) (H:=14) (p:=2884) (u:=3110188108612)
    (by unfold Shape.Bounds shape121; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape121] using g
theorem checked121_19 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+19)) 1 2 := by
  have g := Shape.pump (s:=shape121) (D:=4) (H:=19) (p:=2884) (u:=101914643943410500)
    (by unfold Shape.Bounds shape121; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape121] using g

theorem family121 (h : Int) (hh : 42≤1*h) : Paint (1*h) 1 2 := by
  by_cases e8 : h%4 = 0
  · let m := (h-8)/4
    have he : m*4+8 = h := by unfold m; omega
    have g := checked121_8 m (by omega)
    rw [he] at g
    exact g
  by_cases e9 : h%4 = 1
  · let m := (h-9)/4
    have he : m*4+9 = h := by unfold m; omega
    have g := checked121_9 m (by omega)
    rw [he] at g
    exact g
  by_cases e14 : h%4 = 2
  · let m := (h-14)/4
    have he : m*4+14 = h := by unfold m; omega
    have g := checked121_14 m (by omega)
    rw [he] at g
    exact g
  by_cases e19 : h%4 = 3
  · let m := (h-19)/4
    have he : m*4+19 = h := by unfold m; omega
    have g := checked121_19 m (by omega)
    rw [he] at g
    exact g
  omega

def shape141 : Shape := ⟨1,4,0,1,4⟩
theorem checked141_16 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*8+16)) 1 4 := by
  have g := Shape.pump (s:=shape141) (D:=8) (H:=16) (p:=4372326) (u:=73355462096742)
    (by unfold Shape.Bounds shape141; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape141] using g
theorem checked141_18 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*8+18)) 1 4 := by
  have g := Shape.pump (s:=shape141) (D:=8) (H:=18) (p:=4372326) (u:=4799608341575526)
    (by unfold Shape.Bounds shape141; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape141] using g
theorem checked141_21 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*8+21)) 1 4 := by
  have g := Shape.pump (s:=shape141) (D:=8) (H:=21) (p:=4372326) (u:=2844389542142850918)
    (by unfold Shape.Bounds shape141; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape141] using g
theorem checked141_22 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*8+22)) 1 4 := by
  have g := Shape.pump (s:=shape141) (D:=8) (H:=22) (p:=4372326) (u:=22755034910135859046)
    (by unfold Shape.Bounds shape141; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape141] using g
theorem checked141_23 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*8+23)) 1 4 := by
  have g := Shape.pump (s:=shape141) (D:=8) (H:=23) (p:=4372326) (u:=182040366915401201510)
    (by unfold Shape.Bounds shape141; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape141] using g
theorem checked141_25 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*8+25)) 1 4 := by
  have g := Shape.pump (s:=shape141) (D:=8) (H:=25) (p:=4372326) (u:=11652934029224811083622)
    (by unfold Shape.Bounds shape141; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape141] using g
theorem checked141_27 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*8+27)) 1 4 := by
  have g := Shape.pump (s:=shape141) (D:=8) (H:=27) (p:=4372326) (u:=745640438724626363889510)
    (by unfold Shape.Bounds shape141; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape141] using g
theorem checked141_28 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*8+28)) 1 4 := by
  have g := Shape.pump (s:=shape141) (D:=8) (H:=28) (p:=4372326) (u:=5963053339912397264172902)
    (by unfold Shape.Bounds shape141; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape141] using g

theorem family141 (h : Int) (hh : 42≤1*h) : Paint (1*h) 1 4 := by
  by_cases e16 : h%8 = 0
  · let m := (h-16)/8
    have he : m*8+16 = h := by unfold m; omega
    have g := checked141_16 m (by omega)
    rw [he] at g
    exact g
  by_cases e18 : h%8 = 2
  · let m := (h-18)/8
    have he : m*8+18 = h := by unfold m; omega
    have g := checked141_18 m (by omega)
    rw [he] at g
    exact g
  by_cases e21 : h%8 = 5
  · let m := (h-21)/8
    have he : m*8+21 = h := by unfold m; omega
    have g := checked141_21 m (by omega)
    rw [he] at g
    exact g
  by_cases e22 : h%8 = 6
  · let m := (h-22)/8
    have he : m*8+22 = h := by unfold m; omega
    have g := checked141_22 m (by omega)
    rw [he] at g
    exact g
  by_cases e23 : h%8 = 7
  · let m := (h-23)/8
    have he : m*8+23 = h := by unfold m; omega
    have g := checked141_23 m (by omega)
    rw [he] at g
    exact g
  by_cases e25 : h%8 = 1
  · let m := (h-25)/8
    have he : m*8+25 = h := by unfold m; omega
    have g := checked141_25 m (by omega)
    rw [he] at g
    exact g
  by_cases e27 : h%8 = 3
  · let m := (h-27)/8
    have he : m*8+27 = h := by unfold m; omega
    have g := checked141_27 m (by omega)
    rw [he] at g
    exact g
  by_cases e28 : h%8 = 4
  · let m := (h-28)/8
    have he : m*8+28 = h := by unfold m; omega
    have g := checked141_28 m (by omega)
    rw [he] at g
    exact g
  omega

def shape231 : Shape := ⟨2,3,0,1,3⟩
theorem checked231_8 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+8)) 2 3 := by
  have g := Shape.pump (s:=shape231) (D:=4) (H:=8) (p:=1732) (u:=7096004)
    (by unfold Shape.Bounds shape231; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape231] using g
theorem checked231_17 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+17)) 2 3 := by
  have g := Shape.pump (s:=shape231) (D:=4) (H:=17) (p:=1732) (u:=915060288145092)
    (by unfold Shape.Bounds shape231; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape231] using g
theorem checked231_18 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+18)) 2 3 := by
  have g := Shape.pump (s:=shape231) (D:=4) (H:=18) (p:=1732) (u:=5259745072793284)
    (by unfold Shape.Bounds shape231; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape231] using g
theorem checked231_19 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+19)) 2 3 := by
  have g := Shape.pump (s:=shape231) (D:=4) (H:=19) (p:=1732) (u:=58564237767493316)
    (by unfold Shape.Bounds shape231; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape231] using g

theorem family231 (h : Int) (hh : 42≤1*h) : Paint (1*h) 2 3 := by
  by_cases e8 : h%4 = 0
  · let m := (h-8)/4
    have he : m*4+8 = h := by unfold m; omega
    have g := checked231_8 m (by omega)
    rw [he] at g
    exact g
  by_cases e17 : h%4 = 1
  · let m := (h-17)/4
    have he : m*4+17 = h := by unfold m; omega
    have g := checked231_17 m (by omega)
    rw [he] at g
    exact g
  by_cases e18 : h%4 = 2
  · let m := (h-18)/4
    have he : m*4+18 = h := by unfold m; omega
    have g := checked231_18 m (by omega)
    rw [he] at g
    exact g
  by_cases e19 : h%4 = 3
  · let m := (h-19)/4
    have he : m*4+19 = h := by unfold m; omega
    have g := checked231_19 m (by omega)
    rw [he] at g
    exact g
  omega

def shape161 : Shape := ⟨1,6,0,1,6⟩
theorem checked161_16 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+16)) 1 6 := by
  have g := Shape.pump (s:=shape161) (D:=4) (H:=16) (p:=2884) (u:=198235368213316)
    (by unfold Shape.Bounds shape161; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape161] using g
theorem checked161_29 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+29)) 1 6 := by
  have g := Shape.pump (s:=shape161) (D:=4) (H:=29) (p:=2884) (u:=109014582645010753884801860)
    (by unfold Shape.Bounds shape161; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape161] using g
theorem checked161_30 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+30)) 1 6 := by
  have g := Shape.pump (s:=shape161) (D:=4) (H:=30) (p:=2884) (u:=864388119824453828991011652)
    (by unfold Shape.Bounds shape161; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape161] using g
theorem checked161_31 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+31)) 1 6 := by
  have g := Shape.pump (s:=shape161) (D:=4) (H:=31) (p:=2884) (u:=6915570329829534877965634372)
    (by unfold Shape.Bounds shape161; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape161] using g

theorem family161 (h : Int) (hh : 42≤1*h) : Paint (1*h) 1 6 := by
  by_cases e16 : h%4 = 0
  · let m := (h-16)/4
    have he : m*4+16 = h := by unfold m; omega
    have g := checked161_16 m (by omega)
    rw [he] at g
    exact g
  by_cases e29 : h%4 = 1
  · let m := (h-29)/4
    have he : m*4+29 = h := by unfold m; omega
    have g := checked161_29 m (by omega)
    rw [he] at g
    exact g
  by_cases e30 : h%4 = 2
  · let m := (h-30)/4
    have he : m*4+30 = h := by unfold m; omega
    have g := checked161_30 m (by omega)
    rw [he] at g
    exact g
  by_cases e31 : h%4 = 3
  · let m := (h-31)/4
    have he : m*4+31 = h := by unfold m; omega
    have g := checked161_31 m (by omega)
    rw [he] at g
    exact g
  omega

def shape251 : Shape := ⟨2,5,0,1,5⟩
theorem checked251_12 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+12)) 2 5 := by
  have g := Shape.pump (s:=shape251) (D:=4) (H:=12) (p:=724) (u:=12149670612)
    (by unfold Shape.Bounds shape251; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape251] using g
theorem checked251_18 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+18)) 2 5 := by
  have g := Shape.pump (s:=shape251) (D:=4) (H:=18) (p:=724) (u:=3189603040051924)
    (by unfold Shape.Bounds shape251; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape251] using g
theorem checked251_21 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+21)) 2 5 := by
  have g := Shape.pump (s:=shape251) (D:=4) (H:=21) (p:=724) (u:=1556177482236642004)
    (by unfold Shape.Bounds shape251; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape251] using g
theorem checked251_23 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*4+23)) 2 5 := by
  have g := Shape.pump (s:=shape251) (D:=4) (H:=23) (p:=724) (u:=104517900929766081236)
    (by unfold Shape.Bounds shape251; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape251] using g

theorem family251 (h : Int) (hh : 42≤1*h) : Paint (1*h) 2 5 := by
  by_cases e12 : h%4 = 0
  · let m := (h-12)/4
    have he : m*4+12 = h := by unfold m; omega
    have g := checked251_12 m (by omega)
    rw [he] at g
    exact g
  by_cases e18 : h%4 = 2
  · let m := (h-18)/4
    have he : m*4+18 = h := by unfold m; omega
    have g := checked251_18 m (by omega)
    rw [he] at g
    exact g
  by_cases e21 : h%4 = 1
  · let m := (h-21)/4
    have he : m*4+21 = h := by unfold m; omega
    have g := checked251_21 m (by omega)
    rw [he] at g
    exact g
  by_cases e23 : h%4 = 3
  · let m := (h-23)/4
    have he : m*4+23 = h := by unfold m; omega
    have g := checked251_23 m (by omega)
    rw [he] at g
    exact g
  omega

def shape341 : Shape := ⟨3,4,0,1,4⟩
theorem checked341_10 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*5+10)) 3 4 := by
  have g := Shape.pump (s:=shape341) (D:=5) (H:=10) (p:=13956) (u:=457324164)
    (by unfold Shape.Bounds shape341; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape341] using g
theorem checked341_22 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*5+22)) 3 4 := by
  have g := Shape.pump (s:=shape341) (D:=5) (H:=22) (p:=13956) (u:=31563319112674457220)
    (by unfold Shape.Bounds shape341; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape341] using g
theorem checked341_23 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*5+23)) 3 4 := by
  have g := Shape.pump (s:=shape341) (D:=5) (H:=23) (p:=13956) (u:=252506552875645810308)
    (by unfold Shape.Bounds shape341; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape341] using g
theorem checked341_24 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*5+24)) 3 4 := by
  have g := Shape.pump (s:=shape341) (D:=5) (H:=24) (p:=13956) (u:=2021211224148222817924)
    (by unfold Shape.Bounds shape341; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape341] using g
theorem checked341_26 (m : Int) (hm : 0 ≤ m) :
    Paint (1*(m*5+26)) 3 4 := by
  have g := Shape.pump (s:=shape341) (D:=5) (H:=26) (p:=13956) (u:=129357683617409880176260)
    (by unfold Shape.Bounds shape341; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape341] using g

theorem family341 (h : Int) (hh : 42≤1*h) : Paint (1*h) 3 4 := by
  by_cases e10 : h%5 = 0
  · let m := (h-10)/5
    have he : m*5+10 = h := by unfold m; omega
    have g := checked341_10 m (by omega)
    rw [he] at g
    exact g
  by_cases e22 : h%5 = 2
  · let m := (h-22)/5
    have he : m*5+22 = h := by unfold m; omega
    have g := checked341_22 m (by omega)
    rw [he] at g
    exact g
  by_cases e23 : h%5 = 3
  · let m := (h-23)/5
    have he : m*5+23 = h := by unfold m; omega
    have g := checked341_23 m (by omega)
    rw [he] at g
    exact g
  by_cases e24 : h%5 = 4
  · let m := (h-24)/5
    have he : m*5+24 = h := by unfold m; omega
    have g := checked341_24 m (by omega)
    rw [he] at g
    exact g
  by_cases e26 : h%5 = 1
  · let m := (h-26)/5
    have he : m*5+26 = h := by unfold m; omega
    have g := checked341_26 m (by omega)
    rw [he] at g
    exact g
  omega

def shape115 : Shape := ⟨1,0,1,5,1⟩
theorem checked115_5 (m : Int) (hm : 0 ≤ m) :
    Paint (5*(m*4+5)) 1 (1*(m*4+5)) := by
  have g := Shape.pump (s:=shape115) (D:=4) (H:=5) (p:=242939272706037477) (u:=7024168670857007372005)
    (by unfold Shape.Bounds shape115; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape115] using g
theorem checked115_6 (m : Int) (hm : 0 ≤ m) :
    Paint (5*(m*4+6)) 1 (1*(m*4+6)) := by
  have g := Shape.pump (s:=shape115) (D:=4) (H:=6) (p:=242939272706037477) (u:=512822584545069190835508965)
    (by unfold Shape.Bounds shape115; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape115] using g
theorem checked115_7 (m : Int) (hm : 0 ≤ m) :
    Paint (5*(m*4+7)) 1 (1*(m*4+7)) := by
  have g := Shape.pump (s:=shape115) (D:=4) (H:=7) (p:=242939272706037477) (u:=7541931304740950412740937291493)
    (by unfold Shape.Bounds shape115; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape115] using g
theorem checked115_8 (m : Int) (hm : 0 ≤ m) :
    Paint (5*(m*4+8)) 1 (1*(m*4+8)) := by
  have g := Shape.pump (s:=shape115) (D:=4) (H:=8) (p:=242939272706037477) (u:=80986130604761709431142347092170469)
    (by unfold Shape.Bounds shape115; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape115] using g

theorem family115 (h : Int) (hh : 42≤5*h) : Paint (5*h) 1 (1*h) := by
  by_cases e5 : h%4 = 1
  · let m := (h-5)/4
    have he : m*4+5 = h := by unfold m; omega
    have g := checked115_5 m (by omega)
    rw [he] at g
    exact g
  by_cases e6 : h%4 = 2
  · let m := (h-6)/4
    have he : m*4+6 = h := by unfold m; omega
    have g := checked115_6 m (by omega)
    rw [he] at g
    exact g
  by_cases e7 : h%4 = 3
  · let m := (h-7)/4
    have he : m*4+7 = h := by unfold m; omega
    have g := checked115_7 m (by omega)
    rw [he] at g
    exact g
  by_cases e8 : h%4 = 0
  · let m := (h-8)/4
    have he : m*4+8 = h := by unfold m; omega
    have g := checked115_8 m (by omega)
    rw [he] at g
    exact g
  omega

def shape125 : Shape := ⟨1,0,2,5,1⟩
theorem checked125_4 (m : Int) (hm : 0 ≤ m) :
    Paint (5*(m*4+4)) 1 (2*(m*4+4)) := by
  have g := Shape.pump (s:=shape125) (D:=4) (H:=4) (p:=539619275452366503) (u:=67472887095410343)
    (by unfold Shape.Bounds shape125; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape125] using g
theorem checked125_5 (m : Int) (hm : 0 ≤ m) :
    Paint (5*(m*4+5)) 1 (2*(m*4+5)) := by
  have g := Shape.pump (s:=shape125) (D:=4) (H:=5) (p:=539619275452366503) (u:=7072530924950967205543)
    (by unfold Shape.Bounds shape125; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape125] using g
theorem checked125_6 (m : Int) (hm : 0 ≤ m) :
    Paint (5*(m*4+6)) 1 (2*(m*4+6)) := by
  have g := Shape.pump (s:=shape125) (D:=4) (H:=6) (p:=539619275452366503) (u:=231747821539600453973229223)
    (by unfold Shape.Bounds shape125; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape125] using g
theorem checked125_7 (m : Int) (hm : 0 ≤ m) :
    Paint (5*(m*4+7)) 1 (2*(m*4+7)) := by
  have g := Shape.pump (s:=shape125) (D:=4) (H:=7) (p:=539619275452366503) (u:=7594074635364671812138653367975)
    (by unfold Shape.Bounds shape125; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape125] using g

theorem family125 (h : Int) (hh : 42≤5*h) : Paint (5*h) 1 (2*h) := by
  by_cases e4 : h%4 = 0
  · let m := (h-4)/4
    have he : m*4+4 = h := by unfold m; omega
    have g := checked125_4 m (by omega)
    rw [he] at g
    exact g
  by_cases e5 : h%4 = 1
  · let m := (h-5)/4
    have he : m*4+5 = h := by unfold m; omega
    have g := checked125_5 m (by omega)
    rw [he] at g
    exact g
  by_cases e6 : h%4 = 2
  · let m := (h-6)/4
    have he : m*4+6 = h := by unfold m; omega
    have g := checked125_6 m (by omega)
    rw [he] at g
    exact g
  by_cases e7 : h%4 = 3
  · let m := (h-7)/4
    have he : m*4+7 = h := by unfold m; omega
    have g := checked125_7 m (by omega)
    rw [he] at g
    exact g
  omega

def shape117 : Shape := ⟨1,0,1,7,1⟩
theorem checked117_4 (m : Int) (hm : 0 ≤ m) :
    Paint (7*(m*3+4)) 1 (1*(m*3+4)) := by
  have g := Shape.pump (s:=shape117) (D:=3) (H:=4) (p:=4863753382964562444) (u:=9213692359969461257964044)
    (by unfold Shape.Bounds shape117; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape117] using g
theorem checked117_5 (m : Int) (hm : 0 ≤ m) :
    Paint (7*(m*3+5)) 1 (1*(m*3+5)) := by
  have g := Shape.pump (s:=shape117) (D:=3) (H:=5) (p:=4863753382964562444) (u:=30079252837245051353674439526924)
    (by unfold Shape.Bounds shape117; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape117] using g
theorem checked117_6 (m : Int) (hm : 0 ≤ m) :
    Paint (7*(m*3+6)) 1 (1*(m*3+6)) := by
  have g := Shape.pump (s:=shape117) (D:=3) (H:=6) (p:=4863753382964562444) (u:=63080765175106776681508551766408759820)
    (by unfold Shape.Bounds shape117; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape117] using g

theorem family117 (h : Int) (hh : 42≤7*h) : Paint (7*h) 1 (1*h) := by
  by_cases e4 : h%3 = 1
  · let m := (h-4)/3
    have he : m*3+4 = h := by unfold m; omega
    have g := checked117_4 m (by omega)
    rw [he] at g
    exact g
  by_cases e5 : h%3 = 2
  · let m := (h-5)/3
    have he : m*3+5 = h := by unfold m; omega
    have g := checked117_5 m (by omega)
    rw [he] at g
    exact g
  by_cases e6 : h%3 = 0
  · let m := (h-6)/3
    have he : m*3+6 = h := by unfold m; omega
    have g := checked117_6 m (by omega)
    rw [he] at g
    exact g
  omega

def shape127 : Shape := ⟨1,0,2,7,1⟩
theorem checked127_4 (m : Int) (hm : 0 ≤ m) :
    Paint (7*(m*3+4)) 1 (2*(m*3+4)) := by
  have g := Shape.pump (s:=shape127) (D:=3) (H:=4) (p:=4224319213647450173) (u:=3288384668178795736354877)
    (by unfold Shape.Bounds shape127; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape127] using g
theorem checked127_5 (m : Int) (hm : 0 ≤ m) :
    Paint (7*(m*3+5)) 1 (2*(m*3+5)) := by
  have g := Shape.pump (s:=shape127) (D:=3) (H:=5) (p:=4224319213647450173) (u:=28992518486338710898743801040957)
    (by unfold Shape.Bounds shape127; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape127] using g
theorem checked127_6 (m : Int) (hm : 0 ≤ m) :
    Paint (7*(m*3+6)) 1 (2*(m*3+6)) := by
  have g := Shape.pump (s:=shape127) (D:=3) (H:=6) (p:=4224319213647450173) (u:=60801735163908265825862696550381146173)
    (by unfold Shape.Bounds shape127; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape127] using g

theorem family127 (h : Int) (hh : 42≤7*h) : Paint (7*h) 1 (2*h) := by
  by_cases e4 : h%3 = 1
  · let m := (h-4)/3
    have he : m*3+4 = h := by unfold m; omega
    have g := checked127_4 m (by omega)
    rw [he] at g
    exact g
  by_cases e5 : h%3 = 2
  · let m := (h-5)/3
    have he : m*3+5 = h := by unfold m; omega
    have g := checked127_5 m (by omega)
    rw [he] at g
    exact g
  by_cases e6 : h%3 = 0
  · let m := (h-6)/3
    have he : m*3+6 = h := by unfold m; omega
    have g := checked127_6 m (by omega)
    rw [he] at g
    exact g
  omega

def shape137 : Shape := ⟨1,0,3,7,1⟩
theorem checked137_4 (m : Int) (hm : 0 ≤ m) :
    Paint (7*(m*3+4)) 1 (3*(m*3+4)) := by
  have g := Shape.pump (s:=shape137) (D:=3) (H:=4) (p:=8813425721635520847) (u:=18635087715547242957914447)
    (by unfold Shape.Bounds shape137; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape137] using g
theorem checked137_5 (m : Int) (hm : 0 ≤ m) :
    Paint (7*(m*3+5)) 1 (3*(m*3+5)) := by
  have g := Shape.pump (s:=shape137) (D:=3) (H:=5) (p:=8813425721635520847) (u:=40399172856994448501373405249871)
    (by unfold Shape.Bounds shape137; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape137] using g
theorem checked137_6 (m : Int) (hm : 0 ≤ m) :
    Paint (7*(m*3+6)) 1 (3*(m*3+6)) := by
  have g := Shape.pump (s:=shape137) (D:=3) (H:=6) (p:=8813425721635520847) (u:=82063123156580514688856405500120547663)
    (by unfold Shape.Bounds shape137; decide) (by decide) (by decide) (by decide) (by decide +kernel) m hm
  simpa [shape137] using g

theorem family137 (h : Int) (hh : 42≤7*h) : Paint (7*h) 1 (3*h) := by
  by_cases e4 : h%3 = 1
  · let m := (h-4)/3
    have he : m*3+4 = h := by unfold m; omega
    have g := checked137_4 m (by omega)
    rw [he] at g
    exact g
  by_cases e5 : h%3 = 2
  · let m := (h-5)/3
    have he : m*3+5 = h := by unfold m; omega
    have g := checked137_5 m (by omega)
    rw [he] at g
    exact g
  by_cases e6 : h%3 = 0
  · let m := (h-6)/3
    have he : m*3+6 = h := by unfold m; omega
    have g := checked137_6 m (by omega)
    rw [he] at g
    exact g
  omega
end GP
