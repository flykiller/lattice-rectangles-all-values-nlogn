import FastBrushFeed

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Feed
open Chunk
variable {I B : α → ℕ} {ord : Bool}

def seed (N i : ℕ) (dir : Bool) : ℤ :=
  let d : ℤ := degree N i
  let p := (↑(MainFFT.len N * val (key N i)):ℤ) % d
  let t : ℤ := TwoPass.widthZ N
  if dir then t*d-p else p+(t-1)*d

def target (N i r : ℕ) :=
  TwoPass.bucket (MainFFT.len N) (packet N false i) (Chunk.shift N r)

theorem targetLt (N i r : ℕ) : target N i r < MainFFT.len N := by
  have hp : 0 < MainFFT.len N := by unfold MainFFT.len;positivity
  have hp' : (0:ℤ) < MainFFT.len N := by exact_mod_cast hp
  unfold target TwoPass.bucket
  exact (Int.toNat_lt (Int.emod_nonneg _ hp'.ne')).mpr (Int.emod_lt_of_pos _ hp')

theorem turn (h : Cook.Inputs W) (data : Ledger.Supplied W) (hi : Num W.env I) :
    Z W.env (fun x ↦ ↑(MainFFT.len (W.N x) * val (key (W.N x) (I x)))) :=
  ((Numbers.len h).mul (unit h data hi)).val

theorem remainder (h : Cook.Inputs W) (data : Ledger.Supplied W) (hi : Num W.env I) (dir : Bool) :
    Z W.env (fun x ↦ seed (W.N x) (I x) dir) := by
  have d := (Numbers.modulus h hi).val
  have p := (turn h data hi).mod d
  have t := (Ledger.Windows.widthNum h).val
  cases dir
  · exact p.add ((t.sub (Z.const 1)).mul d)
  · exact (t.mul d).sub p

theorem address (h : Cook.Inputs W) (data : Ledger.Supplied W) (hi : Num W.env I) (hr : Num W.env B) :
    Num W.env (fun x ↦ target (W.N x) (I x) (B x)) := by
  have a := (turn h data hi).div (Numbers.modulus h hi).val
  have k := (hr.val.add (Z.const 1)).sub (Ledger.Windows.widthNum h).val
  exact ((a.add k).mod (Numbers.len h).val).toNat

end Feed
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
