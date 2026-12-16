import FastLedgerNextLayer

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
namespace Spectrum
open Line.ZTransform

variable {R : α → Job}

def layout : Codec Job := (Layers.bundle Codec.vecList).via
    (fun r ↦ (r.depth,r.output,r.output))

theorem measure : Measured layout :=
  Measured.via (Layers.measure (F:=Codec.vecList)
    (Measured.array FixedWidth.vec.measured 0)) _

theorem done (h : Packed W layout R) :
    Packed W Codec.vecList (fun x ↦ (R x).output) :=
  (Packed.split (Packed.split (e:=Codec.unsigned)
    (d:=Codec.vecList.pair Codec.vecList)
    (z:=fun x ↦ ((R x).depth,(R x).output,(R x).output)) h).2).2

theorem words (r : Job) (j : ℕ) :
    (Codec.vecList.pack (r.level j)).length = 3*r.length+1 := by
  change (Codec.vec.arrayWords _).length = _
  rw [FixedWidth.vec.length,Job.count];omega

theorem space (r : Job) : (layout.pack r).length = 6*r.length+5 := by
  change ((Layers.bundle Codec.vecList).pack (r.depth,r.output,r.output)).length = _
  rw [Layers.bundleWidth,← Job.final,words]
  omega

theorem Access.plan (h : Access W R) :
    Layers.Plan W Codec.vecList (fun x ↦ (R x).depth) (fun x ↦ (R x).level)
      (fun x _ ↦ 4*(R x).length+1) := by
  refine ⟨h.depth,h.start.length,fun x i _ ↦ by rw [words,words],h.compact,?_⟩
  intro β U q i v hi hl hv
  exact ((h.extend v).step hi hl hv).emit

theorem Access.program (h : Access W R) :
    Writer W (fun x ↦ layout.pack (R x))
      (fun x ↦ 17*(R x).length*((R x).depth+1)) := by
  have hw := h.plan.uniform h.start.emit
  apply Writer.bound (hw.eq (ys:=fun x ↦ layout.pack (R x)) (by
    intro x
    dsimp only [Layers.result]
    rw [Job.final]
    rfl))
  intro x _
  rw [words]
  have hp : 0 < (R x).length := by unfold Job.length;positivity
  nlinarith [Nat.mul_le_mul_right (R x).depth hp]

end Spectrum
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
