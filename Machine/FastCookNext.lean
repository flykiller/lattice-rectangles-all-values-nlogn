import FastCookStart

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Panel Panel.Ladder Line.ZTransform
namespace Power
variable {b h r : ℕ} {u : Digits.Code} {z : ℂ}
variable {f : α → Digits.Code} {B : α → ℕ}

theorem bitTest {ι : Type} {E : α → ι → ℤ}
    (hn : Num E n) (hd : Z E (fun x ↦ 2^(Ladder.bits (n x)-p x)))
    (hi : ∀ x, p x < Ladder.bits (n x)) :
    Z E (fun x ↦ if prefixAt (n x) (p x+1)%2=0 then 1 else 0) := by
  have hh : Num E (fun x ↦ 2^(Ladder.bits (n x)-(p x+1))) := by
    apply (hd.div (Z.const 2)).eq
    intro x
    simp only [← Nat.sub_sub,Nat.pow_sub_one (by decide : (2:ℕ) ≠ 0)
      (by have := hi x;omega : Ladder.bits (n x)-p x ≠ 0),Int.natCast_ediv,
      Int.natCast_pow,Nat.cast_ofNat]
  apply (((hn.div hh).mod (Num.const 2)).val.equal (Z.const 0)).eq
  intro x
  simp only [prefixAt,Int.natCast_eq_zero]
  split <;> simp_all

theorem nextDigit (B : α → ℕ) (f : α → Digits.Code) (n : α → ℕ) :
    V (line (steps n) (row B f n))
      (fun y ↦ digitAt (B y.1) (f y.1) (n y.1) (y.2.val+1)) := by
  let E := line (steps n) (row B f n)
  have read := fun j ↦ Z.input (E := E) j
  have hc : Num E (fun y ↦ n y.1) := read 1
  have ht := bitTest (p:=fun y : Frame.Step (steps n) => y.2.val)
    hc (read 2) (fun y ↦ y.2.isLt)
  have hv : V E (fun y ↦ (f y.1).eval (high (B y.1) (n y.1))) := ⟨read 5,read 6⟩
  have hz : V E (fun y ↦ digitAt (B y.1) (f y.1) (n y.1) y.2.val) := ⟨read 7,read 8⟩
  have hD : Z E (fun y ↦ 2^level (B y.1) (n y.1) y.2.val) := read 3
  have ho : V E (fun y ↦ (2^(level (B y.1) (n y.1) (y.2.val+1)+4),0)) := by
    refine ⟨(hD.div (Z.const 16)).eq ?_,Z.const 0⟩
    intro y
    have hi : y.2.val < Ladder.bits (n y.1) := y.2.isLt
    rw [levelEq hi,show ∀ m : ℕ, m+8 = m+4+4 by intro;omega,pow_add _ _ 4]
    exact Int.mul_ediv_cancel _ (by decide : (16:ℤ) ≠ 0)
  have hf := V.select ht ho (hv.shrink (read 4))
  have hs := (hz.mul hz).shrink ((Z.const 16).mul hD)
  apply ((hs.mul hf).shrink hD).eq
  intro y
  exact (progress y.2.isLt).symm

end Power
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
