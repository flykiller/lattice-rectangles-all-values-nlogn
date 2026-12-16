import FastLedgerStage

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
variable {S : α → Spec}
variable {F : α → LineData} {u v : α → Digits.Code}

theorem product (hb : Shift W.env n)
    (hu : Num W.env (fun x ↦ (u x).bound)) (hv : Num W.env (fun x ↦ (v x).bound))
    (hf : V W.env (fun x ↦ (u x).eval (n x+Digits.extra ((u x).bound+(v x).bound+1))))
    (hg : V W.env (fun x ↦ (v x).eval (n x+Digits.extra ((u x).bound+(v x).bound+1)))) :
    V W.env (fun x ↦ (Digits.mul (u x) (v x)).eval (n x)) := by
  have g := Scale.unitOfExtra ((hu.add hv).add (Num.const 1))
  exact (hf.mul hg).shrink (g.add (hb.add g)).val

theorem readAt {A : α → Array VecZ} (h : Codec.vec.ArrayView W A) (hi : Num W.env n) :
    V W.env (fun x ↦ load (A x) (n x)) := h.getD hi 0

theorem stageIn {a p' : α → ℕ} {f : α → ℕ → Digits.Code}
    (hi : ∀ x, n x < 2^p x)
    (g : V W.env (fun x ↦ (f x (n x)).eval (t x+Blue.margin (p x) (a x)))) :
    V W.env (fun x ↦ load (stage (p x) (p' x) (a x) (t x) (f x)).input (n x)) := by
  refine g.eq ?_
  intro x
  simp only [stage,ZTransform.loadFn _ (hi x)]

namespace ReadyLine
variable (h : ReadyLine W F)
include h

theorem firstDigit (hi : Num W.env n) (hl : ∀ x, n x < (F x).cfg.length) :
    V W.env (fun x ↦ ((F x).input (n x)).eval (F x).cfg.xBits) := by
  have hp := h.read (q:=id) ⟨fun _ ↦ rfl,fun a ↦ a⟩ hi hl
  have hu : V W.env (fun x ↦ (2^(F x).cfg.leftBits,0)) :=
    ⟨h.setup.leftBits.unit.val,Z.const 0⟩
  have hv : Codec.vec.ArrayView W (fun x ↦ (F x).cfg.front) := h.phases.view.2.2.2.1
  have hf : V W.env (fun x ↦ (Digits.phase (2*(F x).cfg.length) (n x^2)).eval
      (F x).cfg.leftBits) := by
    refine (readAt hv hi).eq ?_
    intro x
    have he : n x < (F x).cfg.L := (hl x).trans_le ((by omega : (F x).cfg.length ≤
      2*(F x).cfg.length).trans (Blue.lengthBound (h.setup.pos x)).1)
    rw [Spec.front,Spec.square,ZTransform.loadFn _ he]
  have e := product (u:=fun x ↦ (F x).digits (n x))
    (v:=fun x ↦ Digits.phase (2*(F x).cfg.length) (n x^2)) h.setup.xBits.unit
    h.setup.amp (Num.const 1) ((hu.mul hp).shrink h.setup.bits.unit.val) hf
  exact e.eq (fun x ↦ by rw [LineData.input,Blue.inputCode,ite_eq_left (hl x)])

end ReadyLine
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
