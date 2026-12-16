import FastLedgerConvolvePasses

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
namespace Convolve
open Line.ZTransform Strand Ledger.Axes
variable {d' e' r l b H A : ℕ} {dir : Bool}
variable {J : α → Job}

theorem access (h : Params W J) (g : Packed W allCode (fun x ↦ all (J x)))
    (hi : Num W.env n) (hl : ∀ x, n x < (J x).shape.size) :
    V W.env (fun x ↦ load (J x).result (n x)) := by
  have ha : Packed W (Axes.completed true) (fun x ↦ (J x).inverse) := g.split.2
  have hv := view true ha hi hl
  refine (finishNum h hv).eq ?_
  intro x
  rw [Job.result,loadFn _ (hl x)]
  rfl

theorem packedVector {A : α → Array VecZ} (hn : Num W.env n)
    (hs : ∀ x, (A x).size = n x)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) → V U.env (fun y ↦ load (A (q y)) (i y))) :
    Issued W (fun x ↦ Codec.vecList.pack (A x)) (fun x ↦ 4*n x+1) :=
  ⟨(Spectrum.vectorWrite hn hs step).emit,Estimate.pack hn hs
    (fun v hi hl ↦ Estimate.slow (step v hi hl))⟩

def storage := (allCode.pair Codec.vecList).via (fun D : Job ↦ (all D,D.result))
def time (P : ℕ) (D : Job) := stageCost P D+(4*D.shape.size+1)+1

theorem measured : Measured storage := Measured.via (Measured.pair Strand.vectorMeasure _) _

theorem Inputs.issue (h : Inputs W J) :
    Issued W (fun x ↦ storage.pack (J x)) (fun x ↦ time (precision (W.N x)) (J x)) := by
  refine Issued.next (F:=allCode) (f:=fun x ↦ all (J x))
    (ys:=fun x ↦ Codec.vecList.pack (J x).result) (r:=fun x ↦ 4*(J x).shape.size+1)
    h.passes measureAll ?_
  intro β U q v a
  refine packedVector (A:=fun y ↦ (J (q y)).result) (v.number h.board.size) (fun _ ↦ Array.size_ofFn) ?_
  exact fun w hi hl ↦ access (h.toParams.extend (w.trans v)) (a.extend w) hi hl

theorem read (h : Packed W storage J) :
    Packed W Codec.vecList (fun x ↦ (J x).result) :=
  (Packed.split (e:=allCode) (d:=Codec.vecList) (z:=fun x ↦ (all (J x),(J x).result)) h).2

end Convolve
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
