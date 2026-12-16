import FastCanopyScatter
import FastLedgerTermsFlag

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

namespace Numbers
open Ledger.Terms
variable {I : α → ℕ} (h : Cook.Inputs W)
include h

theorem radius : Num W.env (fun x ↦ Sweep.radius (W.N x)) :=
  ((Cook.Weights.width h).mul h.modulus).div ((Num.const 32).mul h.root)

theorem wide (hi : Num W.env I) : Num W.env (fun x ↦ width (W.N x) (I x)) :=
  (((Num.const 2).mul (radius h)).div hi).add (Num.const 1)

theorem gap : Num W.env (fun x ↦ stride (W.N x)) :=
  (((Num.const 4).mul (radius h)).add ((Num.const 4).mul h.root)).add (Num.const 1)

theorem count : Num W.env (fun x ↦ slots (W.N x)) :=
  (((Num.const 2).mul h.root).sub (Num.const 1)).mul (gap h)

theorem index (hi : Num W.env I) : Num W.env (fun x ↦ freq (W.N x) (I x)) :=
  (hi.div (gap h)).add (Num.const 1)

theorem turn (hi : Num W.env I) : Num W.env (fun x ↦ lap (W.N x) (I x)) :=
  (hi.mod (gap h)).div (wide h (index h hi))

theorem start (hi : Num W.env I) : Num W.env (fun x ↦ base (W.N x) (I x)) := by
  have v := index h hi
  have l := ((turn h hi).mul h.modulus).sub ((radius h).min (h.modulus.div (Num.const 2)))
  exact ((l.add v).sub (Num.const 1)).div v

theorem stop (hi : Num W.env I) : Num W.env (fun x ↦
    Sweep.lastAt (W.N x) (freq (W.N x) (I x),lap (W.N x) (I x))) :=
  (((turn h hi).mul h.modulus).add
    ((radius h).min ((h.modulus.sub (Num.const 1)).div (Num.const 2)))).div (index h hi)

theorem sample (hi : Num W.env I) : Num W.env (fun x ↦ point (W.N x) (I x)) :=
  (start h hi).add ((hi.mod (gap h)).mod (wide h (index h hi)))

theorem destination (hi : Num W.env I) : Num W.env (fun x ↦ addr (W.N x) (I x)) :=
  (sample h hi).mod h.modulus

theorem selected (hi : Num W.env I) : Flag W (fun x ↦ alive (W.N x) (I x)) :=
  (Flag.lt (sample h hi) h.modulus).both (Flag.le (sample h hi) (stop h hi))

end Numbers
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
