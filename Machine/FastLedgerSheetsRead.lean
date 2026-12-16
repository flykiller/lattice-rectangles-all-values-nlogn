import FastLedgerSheetsJob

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

theorem Issued.sum {f : α → ℕ → ℕ} (hn : Num W.env n) (hp : Num W.env p)
    (ht : ∀ x, (∑ i ∈ range (n x), f x i) ≤ p x)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) → Num U.env (fun y ↦ f (q y) (i y))) :
    Issued W (fun x ↦ Codec.unsigned.pack (∑ i ∈ range (n x), f x i)) (fun x ↦ 2*n x+3) := by
  let S := fun x j ↦ ∑ i ∈ range j, f x i
  have lid (x : α) (j : ℕ) (hj : j ≤ n x) : S x j < p x+1 :=
    Nat.lt_succ_iff.mpr ((sum_le_sum_of_subset (range_mono hj)).trans (ht x))
  have base : Num W.env (fun x ↦ S x 0) := (Num.const 0).eq (by simp [S])
  have hg := Group.Counter.fixed (S:=S) (hp.add (Num.const 1)) hn lid base
  exact (hg (fun v hl hi ha ↦ (ha.add (step v hi hl)).eq
    (fun _ ↦ by simp only [S,sum_range_succ]))).output

namespace Sheets
open Strand
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

structure At (W : World α) (D E : α → ℕ) (ord wt : Bool) : Prop extends data : Inputs W ord wt where
  row : Num W.env D
  modulus : Num W.env E
  hd : ∀ x, D x ∈ Ico 1 (4*(W.N x).sqrt)
  he : ∀ x, E x ∈ divisors (D x)

namespace At
variable (h : At W D E ord wt)
include h

theorem extend (v : Extends U W q) :
    At U (fun y ↦ D (q y)) (fun y ↦ E (q y)) ord wt :=
  ⟨h.data.extend v,v.number h.row,v.number h.modulus,
    fun y ↦ by rw [v.size];exact h.hd _,fun y ↦ h.he _⟩

theorem pos (x : α) : 0 < E x := (block (h.he x)).1
theorem largeE (x : α) : 1 < E x := (mem_filter.mp (h.he x)).2
theorem below (x : α) : E x < 4*(W.N x).sqrt :=
  (block (h.he x)).2.trans_lt (mem_Ico.mp (h.hd x)).2
theorem limit (x : α) : E x < Group.Factors.span (W.N x) := Nat.lt_succ_of_lt (h.below x)

theorem board : Axes.Board W (fun x ↦ (Machine.Mixed.radix (h.pos x)).shape) :=
  Axes.board h.groups h.modulus h.limit h.pos

theorem source (hi : Num W.env I)
    (hl : ∀ x, I x < (Machine.Mixed.radix (h.pos x)).shape.size) :
    let j := fun x ↦ job (W.N x) (D x) (h.pos x) ord wt
    Terms.Stored W (fun x ↦ (j x).first (I x)) ∧ Terms.Stored W (fun x ↦ (j x).second (I x)) := by
  let u := fun x ↦ Machine.Mixed.read (Machine.Mixed.tables (h.pos x)) (I x)
  obtain ⟨ha,hb⟩ := h.groups.toUnit h.modulus h.limit h.pos hi hl
  have hj : Num W.env (fun x ↦ liftIndex (D x) (u x)⁻¹) := (h.row.div h.modulus).mul hb
  exact ⟨Terms.cell h.rows h.row h.hd hj (fun x ↦ (mem_Ico.mp (liftFacts (h.he x) (u x)⁻¹).1).2),
    Kernel.read h.kernels h.modulus h.largeE h.below u ha⟩

end At
end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
