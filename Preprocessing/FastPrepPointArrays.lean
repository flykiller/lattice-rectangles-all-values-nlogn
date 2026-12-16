import FastPrepWriterVectors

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


namespace Points
variable {d : α → ℕ}
open Seeds (steps)

theorem magWriter (hn : Num W.env W.N) (hr : Num W.env (fun x ↦ (W.N x).sqrt))
    (hl : ∀ x, 2^32 ≤ W.N x) :
    Frame.Writer W (fun x ↦ Codec.vecList.pack (magnitudes (W.N x)))
      (fun x ↦ (precision (W.N x)+3)*(magnitudes (W.N x)).size+1) := by
  apply Frame.Writer.vectors (A := magnitudes)
    ((hr.add (Num.const 1)).eq (fun x ↦ (magSize _).symm))
  intro β U q i v hi ht
  exact magnitude ((v.number hn).eq (fun y ↦ (v.size y).symm))
    ((v.number hr).eq (fun y ↦ congrArg Nat.sqrt (v.size y).symm))
    (fun y ↦ (hl (q y)).trans (v.size y).ge) hi ht

theorem rotWriter (hn : Num W.env W.N) (hr : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Frame.Writer W (fun x ↦ Codec.vecList.pack (rotations (W.N x)))
      (fun x ↦ (precision (W.N x)+3)*(rotations (W.N x)).size+1) := by
  apply Frame.Writer.vectors (A := rotations)
    ((Scale.denominator hn).eq (fun x ↦ (rotSize _).symm))
  intro β U q i v hi ht
  exact rotation ((v.number hn).eq (fun y ↦ (v.size y).symm))
    ((v.number hr).eq (fun y ↦ congrArg Nat.sqrt (v.size y).symm)) hi ht

def charge (N : ℕ) :=
  ((precision N+3)*(magnitudes N).size+1)+((precision N+3)*(rotations N).size+1)+1

theorem writer (hn : Num W.env W.N) (hr : Num W.env (fun x ↦ (W.N x).sqrt))
    (hl : ∀ x, 2^32 ≤ W.N x) :
    Frame.Writer W (fun x ↦ Codec.points.pack (Radial.points (W.N x))) (fun x ↦ charge (W.N x)) :=
  (magWriter hn hr hl).join (rotWriter hn hr)
end Points
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
