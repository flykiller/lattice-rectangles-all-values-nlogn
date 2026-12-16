import FastLedgerEstimate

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Line.ZTransform
namespace Strand
open Spectrum

namespace Estimate

theorem slow {v : α → VecZ} (h : V W.env v) : V (SeriesWork.env W) v :=
  ⟨SeriesWork.scalar h.re,SeriesWork.scalar h.im⟩

theorem pack {A : α → Array VecZ} (hn : Num W.env n) (hs : ∀ x, (A x).size = n x)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) →
      V (SeriesWork.env U) (fun y ↦ load (A (q y)) (i y))) :
    Limited W (fun x ↦ Codec.vecList.pack (A x)) := by
  obtain ⟨a,ha⟩ := size hn
  obtain ⟨b,hb⟩ := column (v:=fun x i ↦ load (A x) i) hn step
  obtain ⟨c,hc⟩ := BSize.cost (BSize.Linear.bit.mul a).power
    ((BSize.Linear.bit.mul b).power.add (LogWidth.fixed 2))
  refine ⟨c,fun x hx ↦ Enclosed.up ?_ (hc _ hx)⟩
  refine Enclosed.arrayD (d:=Codec.vec) 0 (a:=A x) ?_ ((hs x).trans_le (ha x hx))
  intro i hi
  exact BSize.vecWord (hb x hx _ (hi.trans_eq (hs x)))

theorem norm {v : VecZ} (h : Bounded c v) (b : ℕ) :
    ‖unpack b v‖ ≤ 2^(c+1) := by
  have aux {z : ℤ} (hz : Width.Small c z) : |(z:ℝ) / 2^b| ≤ 2^c := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^b)]
    refine (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans ?_
    change |z| ≤ (2:ℤ)^c at hz
    exact_mod_cast hz
  rw [pow_succ,mul_two]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (aux h.1) (aux h.2))

theorem exponent (h : Shift W.env n) : Scale.Sized W n := by
  have hn : Num W.env (fun x ↦ 2^n x) := h.val.eq (by simp)
  obtain ⟨c,hc⟩ := size hn
  exact ⟨c,fun x hx ↦ (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hc x hx)⟩

end Estimate
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
