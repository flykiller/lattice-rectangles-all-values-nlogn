import FastLedgerWindowsSum
import FastCookClip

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

def divisor (N H : ℕ) := WindowDigits.total N.sqrt (traceArray N H)
def entry (N H : ℕ) := (seed N H,divisor N H)
def entryCode := seedCode.pair Codec.signed
theorem entryMeasure : Measured entryCode := Measured.pair FixedWidth.signed.measured _

theorem entryLength (N H : ℕ) : (entryCode.pack (entry N H)).length = 12*N.sqrt+9 := by
  change (World.join (seedCode.pack (seed N H)) [_]).length = _
  rw [World.join,List.length_cons,List.length_append,seedLength]
  simp only [List.length_cons,List.length_nil]

theorem diagonal (g : Packed W seedCode (fun x ↦ seed (W.N x) (H x)))
    (hi : Num W.env I) (ht : ∀ x, I x < (W.N x).sqrt) :
    Z W.env (fun x ↦ atTrace (W.N x) (H x) (I x)) := by
  have a : Packed W lineCode (fun x ↦ lineAt (W.N x) (H x) ((W.N x).sqrt-1)) :=
    (Packed.split (Packed.split (Packed.split g).2).2).2
  have r := readAt a hi ht
  exact (r.1.re.add r.2.im).eq (fun x ↦ (Cook.Weights.trace (ht x) _).symm)

theorem Params.sum (h : Params W H) (g : Packed W seedCode (fun x ↦ seed (W.N x) (H x))) :
    Issued W (fun x ↦ Codec.signed.pack (divisor (W.N x) (H x)))
      (fun x ↦ 2*(W.N x).sqrt+3) := by
  have hp := (h.height.add (UnitAt.fixed 1)).power
  have he := gather (f:=fun x ↦ atTrace (W.N x) (H x)) h.root hp
  simp only [divisor,totalEq]
  apply he
  · intro x i hi
    have hn : 2 ≤ W.N x := by have := h.large x;omega
    refine ⟨?_,?_⟩
    · obtain ⟨hl,_⟩ := inRange hn hi (H x) ((W.N x).sqrt-1) 0 0
      obtain ⟨hl',_⟩ := inRange hn hi (H x) ((W.N x).sqrt-1) 1 1
      rw [atTrace,Cook.Weights.trace hi,Cook.Weights.cell]
      exact add_nonneg hl hl'
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using (le_abs_self _).trans (covered hn hi (H x))
  · intro β U q i v hi hl
    have r : Packed U seedCode (fun y ↦ seed (U.N y) (H (q y))) :=
      (g.extend v).eq (fun y ↦ by rw [v.size])
    exact (diagonal r hi (fun y ↦ by rw [v.size]; exact hl y)).eq (fun y ↦ by rw [v.size])

theorem Params.base (h : Params W H) :
    Issued W (fun x ↦ entryCode.pack (entry (W.N x) (H x)))
      (fun x ↦ precision (W.N x)+40*W.N x+1+(2*(W.N x).sqrt+3)+1) := by
  apply Issued.next (F:=seedCode) (f:=fun x ↦ seed (W.N x) (H x))
    (ys:=fun x ↦ Codec.signed.pack (divisor (W.N x) (H x))) (r:=fun x ↦ 2*(W.N x).sqrt+3)
    h.prepare seedMeasure
  intro β U q v g
  have r := (h.extend v).sum (g.eq (fun y ↦ by rw [v.size]))
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at r
  exact r

end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
