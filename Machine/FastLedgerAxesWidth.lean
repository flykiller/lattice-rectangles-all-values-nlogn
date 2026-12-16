import FastLedgerAxesSafe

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
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}
open Strand
variable {S : α → Shape} {B : α → Task} {R : α → Layer} {b' : α → ℕ}

def values (L : ℕ) (R : Layer) := Array.ofFn fun i : Fin L ↦ R.vec i.val
def packet (L : ℕ) (R : Layer) := (R.pitch,R.amp,values L R)
def tape := Codec.unsigned.pair (Codec.unsigned.pair Codec.vecList)

theorem measure : Measured tape := Measured.pair (Measured.pair Strand.vectorMeasure _) _

theorem words (L : ℕ) (R : Layer) : (tape.pack (packet L R)).length = 3*L+5 := by
  simp only [tape,packet,Codec.pairLength,Strand.vectorWords,values,Array.size_ofFn]
  rw [FixedWidth.unsigned,FixedWidth.unsigned];omega

theorem Given.bounded (h : Given W B) (dir : Bool) (hj : ∀ x, n x ≤ (B x).steps) :
    ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ i < (B x).span,
      Bounded (c*precision (W.N x)) (((B x).layer dir (n x)).vec i) := by
  obtain ⟨c,hc⟩ := Estimate.size h.scale
  obtain ⟨d,hd⟩ := h.bits.short
  refine ⟨c+d,?_⟩
  intro x hx i hi
  have he := safe (h.board.positive x) (h.small x hx) dir (hj x) _ hi
  have hf := ((B x).cap (h.board.positive x) dir (hj x)).trans (hc x hx)
  have hr : (((B x).layer dir (n x)).amp:ℝ) ≤ 2^(c*precision (W.N x)) := by exact_mod_cast hf
  exact (unpackBound (he.trans hr)).up (by
    rw [add_mul]; exact Nat.add_le_add_left (hd x hx) _)

theorem Given.vector (h : Given W B) (dir : Bool) (hj : ∀ x, n x ≤ (B x).steps) :
    Limited W (fun x ↦ Codec.vecList.pack (values (B x).span ((B x).layer dir (n x)))) := by
  obtain ⟨c,hc⟩ := h.bounded dir hj
  obtain ⟨d,hd⟩ := Estimate.size h.size
  obtain ⟨C,hC⟩ := BSize.cost (BSize.Linear.bit.mul d).power
    ((BSize.Linear.bit.mul c).power.add (LogWidth.fixed 2))
  refine ⟨C,fun x hx ↦ Enclosed.up ?_ (hC _ hx)⟩
  exact Enclosed.tab (d:=Codec.vec)
    (f:=fun i : Fin (B x).span ↦ ((B x).layer dir (n x)).vec i.val)
    (fun i ↦ BSize.vecWord (hc x hx _ i.isLt)) (hd x hx)

theorem Given.packet (h : Given W B) (dir : Bool) (hj : ∀ x, n x ≤ (B x).steps) :
    Limited W (fun x ↦ tape.pack (Axes.packet (B x).span ((B x).layer dir (n x)))) :=
  Spectrum.mergeBound (Group.smallNatWord h.size
    (fun x ↦ (Task.pitchLe (h.board.positive x) dir (hj x)).2))
    (Spectrum.mergeBound (Group.smallNatWord h.scale
      (fun x ↦ (B x).cap (h.board.positive x) dir (hj x))) (h.vector dir hj))

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
