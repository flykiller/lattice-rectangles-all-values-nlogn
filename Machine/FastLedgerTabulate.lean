import FastLedgerAnswer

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

variable {E : Codec γ} {f : (x : α) → Fin (n x) → γ}

theorem Issued.tabulate (m : Measured E) (hn : Num W.env n)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (hi : ∀ y, i y < n (q y)) →
      Issued U (fun y ↦ E.pack (f (q y) ⟨i y,hi y⟩)) (fun y ↦ t (q y))) :
    Issued W (fun x ↦ E.arrayWords (Array.ofFn (f x)))
      (fun x ↦ (t x+3)*n x+1) := by
  refine ⟨Emits.tabulate (f':=f) m hn (fun v hi hl ↦ (step v hi hl).emit),?_⟩
  let I := {p : α × ℕ // p.2 < n p.1}
  let q : I → α := fun y ↦ y.val.1
  let i : I → ℕ := fun y ↦ y.val.2
  have hi : ∀ y, i y < n (q y) := fun y ↦ y.property
  obtain ⟨d,hd⟩ := (step (Strand.Estimate.over W q i) (Strand.Estimate.index hn hi) hi).small
  obtain ⟨a,ha⟩ := Strand.Estimate.size hn
  obtain ⟨c,hc⟩ := BSize.cost (BSize.Linear.bit.mul a).power (BSize.Linear.bit.mul d).power
  refine ⟨c,fun x hx ↦ Enclosed.up ?_ (hc _ hx)⟩
  exact Enclosed.tab (d:=E) (f:=f x) (fun j ↦ hd ⟨(x,j.val),j.isLt⟩ hx) (ha _ hx)

theorem tabGet {deflt : γ} (g : Packed W (E.array deflt) (fun x ↦ Array.ofFn (f x)))
    (idx : (x : α) → Fin (n x)) (h : Num W.env (fun x ↦ (idx x).val)) :
    Packed W E (fun x ↦ f x (idx x)) := by
  refine (g.get h (fun x ↦ by rw [Array.size_ofFn]; exact (idx x).isLt)).eq ?_
  intro x
  rw [Array.getElem_ofFn]
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
