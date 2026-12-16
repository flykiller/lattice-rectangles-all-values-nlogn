import FastLedgerConvolveBatch
import FastDemand
import MemoCost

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
namespace Windows
open Strand
variable {b H I J : α → ℕ} {a' b' d' e' r l : ℕ}

theorem widthNum (h : Cook.Inputs W) : Num W.env (fun x ↦ Spread.TwoPass.widthZ (W.N x)) := by
  have hc : Num W.env (fun x ↦ 2^Nat.clog 2 (W.N x)) := by
    refine Scale.shift (Scale.ceilLog h.input) ⟨1,fun x _ ↦ ?_⟩
    rw [one_mul]
    exact Nat.clog_mono_right _ (Nat.le_add_right _ _)
  have he := (Num.const 8).mul hc
  exact ((((((hc.add ((Num.const 5).mul h.input)).mul h.digits).add he).sub (Num.const 1)).div he).add
    (Num.const 20))

theorem floor (h : Cook.Inputs W) : UnitAt W (fun x ↦ Memo.floorBits (W.N x)) := by
  have he := (((Num.const 12).mul (widthNum h)).add ((Num.const 5).mul h.digits)).add (Num.const 26)
  have hh : Num W.env (fun x ↦ Memo.floorBits (W.N x)) := h.fftDigits.add he
  refine ⟨hh,Scale.unitOfLinear (a:=Memo.floorBits) hh ⟨746,?_⟩⟩
  intro N hn
  have ht := Memo.levelWidth (by omega : 2 ≤ N) (B:=Memo.floorBits N) (by unfold Memo.count;omega)
  have := precisionPos N
  omega

theorem levels (h : Cook.Inputs W) : Num W.env (fun x ↦ Memo.count (W.N x)) :=
  (Num.const 128).mul (h.digits.add (Num.const 1))

theorem width (h : Cook.Inputs W) : Num W.env (fun x ↦ Memo.width (W.N x)) :=
  ((Num.const 2).mul h.root).add (Num.const 1)

theorem used (h : Cook.Inputs W) : UnitAt W (fun x ↦ Machine.magnitude (W.N x)) := by
  have hu : Num W.env (fun x ↦ 100*(precision (W.N x)+5)) :=
    (Num.const 100).mul (h.digits.add (Num.const 5))
  exact (floor h).add ⟨hu,Scale.unitOfLinear (a:=fun N ↦ 100*(precision N+5)) hu
    ⟨600,fun N _ ↦ by dsimp only; have := precisionPos N; omega⟩⟩

theorem level (h : Cook.Inputs W) (hi : Num W.env I) (hl : ∀ x, I x < Memo.count (W.N x)) :
    UnitAt W (fun x ↦ Memo.floorBits (W.N x)+I x) := by
  have he : Scale.Sized W I := by
    refine ⟨256,?_⟩
    intro x _
    have := precisionPos (W.N x)
    have hh := hl x
    unfold Memo.count at hh
    omega
  exact (floor h).add ⟨hi,Scale.shift hi he⟩

end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
