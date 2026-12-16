import FastLedgerWindowsPage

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

def bits (N i : ℕ) := Memo.floorBits N+i+Digits.extra N.sqrt
def planes (N : ℕ) := Array.ofFn fun i : Fin (Memo.count N) ↦ page N (bits N i.val)
def archive := (pageCode.array (page 0 0)).via planes

theorem measureArchive : Measured archive := Measured.via (Measured.array pageMeasure _) _

theorem generate (h : Cook.Inputs W) :
    Issued W (fun x ↦ archive.pack (W.N x))
      (fun x ↦ (fee (W.N x)+3)*Memo.count (W.N x)+1) := by
  refine Issued.tabulate (E:=pageCode)
    (f:=fun x (i : Fin (Memo.count (W.N x))) ↦ page (W.N x) (bits (W.N x) i.val))
    (t:=fun x ↦ fee (W.N x)) pageMeasure (levels h) ?_
  intro β U q i v hi hl
  have ha := h.extend v
  have hb := (level ha hi (fun y ↦ by rw [v.size];exact hl y)).add (UnitAt.guard ha.root)
  have gr := issue ha hb
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at gr
  exact gr

theorem words (N : ℕ) : (archive.pack N).length = Memo.count N*(16*N.sqrt+14)+1 := by
  have he := Ledger.tabLength pageCode (fun i : Fin (Memo.count N) ↦ page N (bits N i.val))
    (fun _ ↦ 16*N.sqrt+13) (fun _ ↦ pageLength ..)
  change (pageCode.arrayWords (planes N)).length = _
  rw [planes,he,sum_const,card_range,smul_eq_mul]
  ring

theorem space : Tapes.LinearSpace archive := by
  refine ⟨19201,fun N hn ↦ ?_⟩
  rw [words,Memo.count]
  have hm := Nat.mul_le_mul_right (16*N.sqrt+14)
    (Nat.mul_le_mul_left 128 (Nat.add_le_add_right (Memo.precisionRoot N) 1))
  have hk := Nat.sqrt_le N
  have hl := Nat.sqrt_le_self N
  nlinarith

theorem time (hn : 2^32 ≤ N) :
    (fee N+3)*Memo.count N+1 ≤ 26369*(N*precision N) := by
  have hf := budget hn
  have hp := precisionPos N
  have hg := Nat.mul_le_mul (by omega : fee N+3 ≤ 103*N)
    (by rw [Memo.count];omega : Memo.count N ≤ 256*precision N)
  have hh : 0 < N*precision N := Nat.mul_pos (by omega) hp
  nlinarith

theorem recipe : Arena.Recipe archive := by
  refine Issued.recipe measureArchive space ?_
  intro α W h
  exact Issued.total (generate h) 26369 (fun _ ↦ time)

end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
