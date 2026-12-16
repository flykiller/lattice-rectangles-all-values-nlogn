import FastRadialWidth
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

open Seeds (steps common)
attribute [local irreducible] K D den common
def negative : Block := .op .sub 4 4 5 ▷ .op .sub 5 5 5
def radiusCore := prepareAngle ▷ negative ▷ phaseChain

theorem radiusSpec (s : Bank w) (h0 : s 0 = (i:Word w)) (h1 : s 1 = (n:Word w))
    (h5 : s 5 = (common H:Word w)) (hi : i < n) (hn : 0 < n)
    (hs : n ≤ 2^R) (hh : H ≤ R) (hw : 22*R+1800 ≤ w) :
    ∃ t, Bound (H:Word w) radiusCore s t (coreCost w H+2) ∧ Holds t (Radial.value H i n) := by
  have ht : steps H = 3*(H+80) := rfl
  obtain ⟨r,hr,hv,h6,h7⟩ := initialSpec s h0 h1 h5 hi.le hn hs (by omega)
  rw [Nat.mod_eq_of_lt hi] at hv
  let a := gate r .sub 4 4 5
  let b := gate a .sub 5 5 5
  have hb : Does (H:Word w) negative r b 2 := .seq (.op ..) (.op ..)
  have he : Holds b (Radial.first H i n) := by
    constructor
    · change alu .sub (r 4) (r 5) = Int.cast
        ((2:ℤ)^(2*steps H)-Seeds.linearDigit (steps H) (common H) (2*↑i) n)
      rw [subEq,hv.1,hv.2,Int.cast_sub]
      rfl
    · change alu .sub (a 5) (a 5) = Int.cast (0:ℤ)
      rw [subEq,sub_self,Int.cast_zero]
  let v := Radial.first H i n
  have hv0 : Holds b (Seeds.iterate (2^(2*steps H)) v 0) := he
  obtain ⟨u,hu,huv,u6⟩ := chainSpec (H:Word w) b v hv0
    (show b 6 = ((2*steps H:ℕ):Word w) from h6) (show b 7 = (steps H:Word w) from h7)
    ((show steps H < w by omega).trans Nat.lt_two_pow_self) (by omega)
    (by omega : 12*R+1102+1 < w) (fun j hj => (Radial.sizes (j:=j) hi hh (by omega)).2.1)
  rw [zero_add] at huv
  obtain ⟨t,he,he'⟩ := finishSpec u huv u6 (by omega : H ≤ 2*steps H)
    (by omega) (by omega : 12*R+1102+1 < w) (Radial.sizes hi hh le_rfl).2.2
  exact ⟨t,(hr.seq (hb.bound.seq (hu.seq he.bound))).up (by unfold coreCost; omega),he'⟩

def radiusProgram : Program :=
  piBlock.emit 0 ++ (fetchArgs ++ (radiusCore.emit (piBlock.len+4) ++ [.halt]))
