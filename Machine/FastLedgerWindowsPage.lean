import FastLedgerWindowsValues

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
open Cook.Weights WindowDigits

def values (N b : ℕ) := Array.ofFn fun i : Fin (Memo.width N) ↦ raw N b i.val
def page (N b : ℕ) := (slab N b,values N b)
def pageCode := entryCode.pair (Codec.signed.array 0)

theorem pageMeasure : Measured pageCode :=
  Measured.pair (Measured.array FixedWidth.signed.measured 0) _

theorem pageLength (N b : ℕ) : (pageCode.pack (page N b)).length = 16*N.sqrt+13 := by
  rw [pageCode,page,Codec.pairLength,slab,entryLength]
  change _ + (Codec.signed.arrayWords (values N b)).length + 1 = _
  rw [FixedWidth.signed.length,values,Array.size_ofFn,Memo.width]
  omega

def fee (N : ℕ) := precision N+40*N+1+(2*N.sqrt+3)+1+((2*N.sqrt+3+3)*Memo.width N+1)+1

theorem budget (hn : 2^32 ≤ N) : fee N ≤ 100*N := by
  have hp := Seeds.precisionSmall (by omega : 2 ≤ N)
  have hk := Nat.sqrt_le N
  have hl := Nat.sqrt_le_self N
  rw [fee,Memo.width]
  nlinarith

theorem row (h : Cook.Inputs W) (hb : UnitAt W b)
    (g : Packed W entryCode (fun x ↦ slab (W.N x) (b x))) :
    Issued W (fun x ↦ Codec.signed.arrayWords (values (W.N x) (b x)))
      (fun x ↦ (2*(W.N x).sqrt+3+3)*Memo.width (W.N x)+1) := by
  refine Issued.tabulate (E:=Codec.signed)
    (f:=fun x (i : Fin (Memo.width (W.N x))) ↦ raw (W.N x) (b x) i.val)
    (t:=fun x ↦ 2*(W.N x).sqrt+3) FixedWidth.signed.measured (width h) ?_
  intro β U q i v hi _
  have gr := accumulate (h.extend v) (hb.extend v) ((g.extend v).eq (fun y ↦ by rw [v.size])) hi
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at gr
  exact gr

theorem issue (h : Cook.Inputs W) (hb : UnitAt W b) :
    Issued W (fun x ↦ pageCode.pack (page (W.N x) (b x))) (fun x ↦ fee (W.N x)) := by
  refine Issued.next (F:=entryCode) (f:=fun x ↦ slab (W.N x) (b x))
    (ys:=fun x ↦ Codec.signed.arrayWords (values (W.N x) (b x)))
    (r:=fun x ↦ (2*(W.N x).sqrt+3+3)*Memo.width (W.N x)+1) (upper h hb).base entryMeasure ?_
  intro β U q v g
  have gr := row (h.extend v) (hb.extend v) (g.eq (fun y ↦ by rw [v.size]))
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at gr
  exact gr

end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
