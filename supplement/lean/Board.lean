import Join
set_option autoImplicit false
namespace GP

def digit (bits : Nat) (i : Int) := cell (bits >>> (3*i.toNat))

namespace Shape
def word (s : Shape) (H d : Int) (bits : Nat) :=
  wind H d (fun i j => digit bits (i*s.w+j%s.w))

theorem word_v (s : Shape) (H d : Int) (bits : Nat) : VPer s.w (s.word H d bits) := by
  apply wind_v
  intro i j
  dsimp only
  rw [Int.add_emod_right]

def scanGrid (s : Shape) (H d : Int) (bits : Nat) :=
  scan 0 H (fun i => scan 0 s.w (s.loc (s.word H d bits) i))

theorem scanGrid_ok {s : Shape} {H d : Int} {bits : Nat} (hh : 0<H) (hw : 0<s.w)
    (h : s.scanGrid H d bits=true) : s.Ready H d (s.word H d bits) := by
  apply fromBand s (B:=0) hh (wind_shift _ hh d) (s.word_v _ _ _)
  intro i j hi hu
  change s.loc (s.word H d bits) i j = true
  rw [← (s.local_v (s.word_v H d bits) i).wrap j]
  exact scan_ok (scan_ok h hi (by omega)) (Int.emod_nonneg j (by omega)) (Int.emod_lt_of_pos j hw)

def test (s : Shape) (D H : Int) (p u : Nat) : Bool :=
  s.scanGrid D 0 p && s.scanGrid H 1 u &&
    scan 0 (2*s.R) (fun i => scan 0 s.w (fun j =>
      decide (s.word H 1 u i j = s.word D 0 p i j)))

theorem pump {s : Shape} {D H : Int} {p u : Nat} (hs : s.Bounds) (hw : 0<s.w)
    (hd : 0<D) (hh : 2*s.R<H) (h : s.test D H p u = true)
    (m : Int) (hm : 0 ≤ m) :
    Paint (s.w*(m*D+H)) s.p (s.q+s.r*(m*D+H)) := by
  simp only [test,Bool.and_eq_true] at h
  have hr := hs.1
  have a := scanGrid_ok hd hw h.1.1
  have b := scanGrid_ok (by omega : 0<H) hw h.1.2
  apply insert hs hd hh a b _ m hm
  intro i j hi hu
  rw [← (a.2.1 i).wrap j,← (b.2.1 i).wrap j]
  exact of_decide_eq_true (scan_ok (scan_ok h.2 hi hu) (Int.emod_nonneg j (by omega)) (Int.emod_lt_of_pos j hw))

end Shape
end GP
