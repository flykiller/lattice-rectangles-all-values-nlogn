import FastLedgerBinsTriple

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
namespace Bins
open Strand Ledger.Group
variable {d' e' r l : ℕ} {u v : ℕ → ℤ}
variable {addr : α → ℕ → ℕ} {f : α → ℕ → ℤ}
variable {stream : α → ℕ → Sample}

theorem issue (hp : Num W.env p) (hn : Num W.env n) (hl : ∀ x, ∀ i < n x, addr x i < p x)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) → Num U.env (fun y ↦ addr (q y) (i y)) ∧
        Num U.env (fun y ↦ (stream (q y) (i y)).1) ∧ V U.env (fun y ↦ (stream (q y) (i y)).2)) :
    Issued W (fun x ↦ triplet.pack (three (p x) (n x) (addr x) (stream x)))
      (fun x ↦ fee (p x) (n x)) := by
  have ha : Inputs W p n addr (fun x ↦ first (stream x)) :=
    ⟨hp,hn,hl,fun v hi he ↦ ⟨(step v hi he).1,(step v hi he).2.1.val⟩⟩
  have hb : Inputs W p n addr (fun x ↦ real (stream x)) :=
    ⟨hp,hn,hl,fun v hi he ↦ ⟨(step v hi he).1,(step v hi he).2.2.re⟩⟩
  have hc : Inputs W p n addr (fun x ↦ imag (stream x)) :=
    ⟨hp,hn,hl,fun v hi he ↦ ⟨(step v hi he).1,(step v hi he).2.2.im⟩⟩
  exact Issued.pair measureOutput ha.run (Issued.pair measureOutput hb.run hc.run)

end Bins
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
