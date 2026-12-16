import FastPrepDepth

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


namespace Generator
attribute [local irreducible] LeafBank.scaleDepth LeafBank.expCode


noncomputable def reduced (u : Digits.Code) (z : ℂ) := z / 2^LeafBank.scaleDepth u

theorem reducedSmall {u : Digits.Code} {z : ℂ} (h : Good u z) : ‖reduced u z‖ ≤ 1 := by
  rw [show reduced u z = Seeds.seedArg z (LeafBank.scaleDepth u) from rfl,Seeds.seedNorm,
    div_le_one (by positivity)]
  exact LeafBank.scaleBound h

theorem reducedGood {u : Digits.Code} {z : ℂ} (h : Good u z) :
    Good (Digits.add (Digits.divide u (2^LeafBank.scaleDepth u)) (Digits.num 1))
      (reduced u z+1) := by
  have hr : Good (Digits.divide u (2^LeafBank.scaleDepth u)) (reduced u z) := by
    simpa only [reduced,Nat.cast_pow,Nat.cast_ofNat] using
      h.divideNat (show 0 < 2^LeafBank.scaleDepth u by positivity)
  exact hr.plus (by simpa using goodNum 1)

theorem exponential (hu : Generator W u') (h : ∀ x, Good (u' x) (z x))
    (hk : ∀ x, LeafBank.scaleDepth (u' x) ≤ k) :
    Generator W (fun x ↦ LeafBank.expCode (u' x)) := by
  have ht := shift hu.scaleDepth ⟨k,fun x _ ↦
    (hk x).trans (Nat.le_mul_of_pos_right _ (precisionPos _))⟩
  have one := num (W := W) (Num.const 1)
  have he := one.half (z := fun _ ↦ 1) (fun _ ↦ by simpa using goodNum 1)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hs := fun x ↦ reducedSmall (h x)
  have hv := ((hu.divide ht).add one).half (fun x ↦ reducedGood (h x))
    (fun x ↦ (norm_add_le _ _).trans (by rw [norm_one]; linarith [hs x]))
    (fun x ↦ by
      rw [Complex.add_re,Complex.one_re]
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans (hs x))).1])
  exact ((hv.mul (he.inv (Num.const 1))).square hu.scaleDepth hk).eq
    (by intro; rw [LeafBank.expCode])

theorem geom (h : Generator W u') (hn : Num (env W) n) :
    Generator W (fun x ↦ Digits.geomAt (n x) (u' x)) :=
  h.mul (((num (Num.const 1)).sub h).inv hn)

theorem moment (h : Generator W u') (hn : Num (env W) n) :
    Generator W (fun x ↦ Digits.momentAt (n x) (u' x)) :=
  (h.geom hn).mul (((num (Num.const 1)).sub h).inv hn)

theorem probe (h : Generator W u') (hn : Shift (env W) n) (hp : Shift (env W) p) :
    V (env W) (fun x ↦ (LeafBank.probe (n x) (p x) (u' x)).1) :=
  (h.eval _ (hn.add hp)).shrink hp.val

end Generator
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
