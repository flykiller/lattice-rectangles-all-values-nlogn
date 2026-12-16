import FastLedgerSix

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

namespace Given
variable (h : Given W S)
include h

theorem roots (hp : Num W.env p) (hb : UnitAt W t) :
    Issued W (fun x ↦ Codec.vecList.pack (twiddle (S x).m (p x) (t x)))
      (fun x ↦ (precision (W.N x)+3)*(S x).L+1) :=
  phaseTable (f:=fun x i ↦ p x*i) h.L h.L (fun x ↦ by positivity) hb
    (fun v hi ↦ (v.number hp).mul hi)

theorem squares (hb : UnitAt W t) :
    Issued W (fun x ↦ Codec.vecList.pack ((S x).square (t x)))
      (fun x ↦ (precision (W.N x)+3)*(S x).L+1) :=
  phaseTable (f:=fun _ i ↦ i^2) h.L ((Num.const 2).mul h.length)
    (fun x ↦ by have := h.pos x;omega) hb (fun _ hi ↦ hi.pow 2)

theorem kernel :
    Issued W (fun x ↦ Codec.vecList.pack (S x).kernel)
      (fun x ↦ (precision (W.N x)+3)*(S x).L+1) :=
  phaseTable (f:=fun x i ↦ (2*(S x).length-1)*(i^2+(S x).length^2)) h.L
    ((Num.const 2).mul h.length) (fun x ↦ by have := h.pos x;omega) h.yBits
    (fun v hi ↦ (((Num.const 2).mul (v.number h.length)).sub (Num.const 1)).mul
      ((hi.pow 2).add ((v.number h.length).pow 2)))

theorem prepare :
    Issued W (fun x ↦ tables.pack (S x))
      (fun x ↦ 107*(S x).length*precision (W.N x)) := by
  have ha := prepend (S:=S) (F:=Spec.back) (D:=side Spec.kernel) (h.squares h.lastBits) h.kernel
  have hb := prepend (S:=S) (F:=Spec.front) (h.squares h.leftBits) ha
  have hc := prepend (S:=S) (F:=Spec.zRoots) (h.roots (h.L.sub (Num.const 1)) h.zBits) hb
  have hd := prepend (S:=S) (F:=Spec.yRoots) (h.roots (Num.const 1) h.yBits) hc
  have he := prepend (S:=S) (F:=Spec.xRoots) (h.roots (Num.const 1) h.xBits) hd
  refine he.bound ?_
  intro x _
  have hu : (S x).L ≤ 4*(S x).length := (Blue.lengthBound (h.pos x)).2
  have hp := precisionPos (W.N x)
  have hn := h.pos x
  nlinarith [Nat.mul_le_mul_left (precision (W.N x)+3) hu]

theorem storage (x : α) : (tables.pack (S x)).length ≤ 83*(S x).length := by
  rw [tableSize]
  have hu : (S x).L ≤ 4*(S x).length := (Blue.lengthBound (h.pos x)).2
  have := h.pos x
  omega
end Given
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
