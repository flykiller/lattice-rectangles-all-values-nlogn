import FastLedgerModCompute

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

variable {E : Codec γ} {f : (x : α) → Fin (n x) → γ} {C' : α → ℕ → ℕ}

def amount (n : ℕ) (cost : ℕ → ℕ) := (∑ i ∈ range n, (cost i + 3))+1

theorem emitArray {A : α → Array γ} (m : Measured E) (s : Num W.env (countOf A))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (hi : ∀ y, i y < (A (q y)).size) →
      Emits U (fun y ↦ E.pack ((A (q y))[i y]'(hi y))) (fun y ↦ C' (q y) (i y))) :
    Emits W (fun x ↦ E.arrayWords (A x)) (fun x ↦ amount (A x).size (C' x)) := by
  constructor
  intro β Y q p v l b
  let B := fun y ↦ A (q y)
  have pl : Y.Plan p E B := ⟨l,v.number s⟩
  have ext := Plan.valueView (X := Y) (n := p) (e := E) (A := B)
  have ho := pl.measuredLinks b m
  apply pl.array (cost:=fun y ↦ C' (q y)) (uses:=fun y i ↦ ∑ j ∈ range i, (C' (q y) j+3)) ho
  · have hl := b.move ext.size
    exact (step (ext.trans v) pl.itemNumber (fun y ↦ y.2.isLt)).save (pl.locatedItem ho)
      (hl.get (n := fun y ↦ y.2.val) (fun y ↦ y.2.isLt))
  · intro y _ i _
    rw [sum_range_succ,Nat.add_comm]

theorem Issued.varTab (m : Measured E) (hn : Num W.env n)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (hi : ∀ y, i y < n (q y)) →
      Issued U (fun y ↦ E.pack (f (q y) ⟨i y,hi y⟩)) (fun y ↦ C' (q y) (i y))) :
    Issued W (fun x ↦ E.arrayWords (Array.ofFn (f x)))
      (fun x ↦ amount (n x) (C' x)) := by
  constructor
  · let A := fun x ↦ Array.ofFn (f x)
    have hs : Num W.env (countOf A) := hn.eq (by intro; simp only [A,countOf,Array.size_ofFn])
    apply Emits.bound (t := fun x ↦ amount (A x).size (C' x))
    · apply emitArray (C':=C') m hs
      intro β U q i v hi hl
      have hu : ∀ y, i y < n (q y) := fun y ↦ by simpa only [A,Array.size_ofFn] using hl y
      apply (step v hi hu).emit.eq
      intro y
      simp only [A,Array.getElem_ofFn]
    · intro x _
      rw [show (A x).size = n x from Array.size_ofFn]
  · let I := {p : α × ℕ // p.2 < n p.1}
    let q : I → α := fun y ↦ y.val.1
    let i : I → ℕ := fun y ↦ y.val.2
    have hi : ∀ y, i y < n (q y) := fun y ↦ y.property
    obtain ⟨d,hd⟩ := (step (Strand.Estimate.over W q i) (Strand.Estimate.index hn hi) hi).small
    obtain ⟨a,ha⟩ := Strand.Estimate.size hn
    obtain ⟨c,hc⟩ := BSize.cost (BSize.Linear.bit.mul a).power (BSize.Linear.bit.mul d).power
    refine ⟨c,fun x hx ↦ Enclosed.up ?_ (hc _ hx)⟩
    exact Enclosed.tab (d:=E) (f:=f x) (fun j ↦ hd ⟨(x,j.val),j.isLt⟩ hx) (ha _ hx)
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
