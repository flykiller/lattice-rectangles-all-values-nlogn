import FastReapMove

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
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

namespace Vector
variable {f : α → ℤ} {S : ℕ → ℕ} {a' : ℕ → ℕ → ℤ}

theorem one (h : Z W.env f) :
    Issued W (fun x ↦ Codec.signed.pack (f x)) (fun _ ↦ 1) := by
  obtain ⟨k,hk⟩ := Estimate.size h.natAbs
  exact ⟨(Fields.single h).writer.emit,⟨k,fun x hx ↦
    Enclosed.single (z:=f x) (hk x hx) (Nat.one_le_pow _ _ (by decide))⟩⟩

theorem write (hn : Num W.env (fun x ↦ S (W.N x)))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < S (U.N y)) → Z U.env (fun y ↦ a' (U.N y) (i y))) :
    Issued W (fun x ↦ Bins.code.pack (Bins.row (S (W.N x)) (a' (W.N x))))
      (fun x ↦ 4*S (W.N x)+1) := by
  refine Issued.tabulate (E:=Codec.signed) (t:=fun _ ↦ 1)
    (f:=fun x (i : Fin (S (W.N x))) ↦ a' (W.N x) i.val) FixedWidth.signed.measured hn ?_
  intro β U q i v hi hl
  have ha := step v hi (fun y ↦ by rw [v.size];exact hl y)
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at ha
  exact one ha

theorem length (a' : ℕ → ℕ → ℤ) (hn : Num W.env (fun x ↦ S (W.N x))) :
    Num W.env (fun x ↦ (Bins.code.pack (Bins.row (S (W.N x)) (a' (W.N x)))).length) :=
  ((hn.add hn).add (Num.const 1)).eq (fun _ ↦ (Bins.len _ _).symm)

end Vector
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
