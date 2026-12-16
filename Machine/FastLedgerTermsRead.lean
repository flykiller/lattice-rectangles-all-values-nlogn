import FastLedgerTermsBudget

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
namespace Terms
open Strand
variable {b H I J D A R : α → ℕ} {a' b' d' e' r l : ℕ}
variable {ord wt variableSide : Bool} {u v : α → Digits.Code} {P Q : α → Prop}

def saved (N : ℕ) (u : Digits.Code) :=
  ∀ b, b+2 ≤ Machine.magnitude N → u.eval b =
    ZTransform.shrink (2^(Machine.magnitude N-b)) (u.eval (Machine.magnitude N))

theorem stored (N : ℕ) (u : Digits.Code) :
    saved N (Cached.save (Machine.magnitude N) u) := by
  intro b hb
  simp only [Cached.save,Cached.stored,ite_eq_left hb,
    ite_eq_right (by omega : ¬ Machine.magnitude N+2 ≤ Machine.magnitude N)]

structure Stored (W : World α) (u : α → Digits.Code) : Prop where
  data : Scan.format.view W (fun x ↦ Scan.sample (Machine.magnitude (W.N x)) (u x))
  rounds : ∀ x, saved (W.N x) (u x)

theorem Stored.bound (h : Stored W u) : Num W.env (fun x ↦ (u x).bound) := h.data.1

theorem Stored.eval (h : Stored W u) (g : Cook.Inputs W) (hb : Shift W.env b)
    (hl : ∀ x, b x+2 ≤ Machine.magnitude (W.N x)) :
    V W.env (fun x ↦ (u x).eval (b x)) := by
  have v : V W.env (fun x ↦ (u x).eval (Machine.magnitude (W.N x))) := h.data.2
  exact (v.shrink ((Windows.used g).unit.sub hb).val).eq (fun x ↦ (h.rounds x _ (hl x)).symm)

def shelf (ord wt : Bool) (N d : ℕ) :=
  (Machine.shelf (Memo.build N) N ord wt).getD d Machine.empty

theorem shelfEq (hd : d' ∈ Ico 1 (4*N.sqrt)) (ord wt : Bool) :
    shelf ord wt N d' = Scan.weights N d' ord wt := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  simp only [shelf,Machine.shelf,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hu,
    Option.getD_some,ite_eq_right (show d' ≠ 0 by omega),Scan.weights]

theorem head (g : Tapes.Present W (Scan.archive ord wt)) (hd : Num W.env D)
    (hl : ∀ x, D x ∈ Ico 1 (4*(W.N x).sqrt)) :
    Stored W (fun x ↦ (shelf ord wt (W.N x) (D x)).head) := by
  refine ⟨?_,?_⟩
  · have a := Scan.load g hd (fun x ↦ (mem_Ico.mp (hl x)).2)
    apply Scan.format.eq (Scan.fetch a (Num.const 0) (fun _ ↦ Nat.zero_le _) false)
    intro x
    rw [shelfEq (hl x),Scan.fixedEq]
  · intro x
    rw [shelfEq (hl x)]
    exact stored _ _

theorem cell (g : Tapes.Present W (Scan.archive ord wt)) (hd : Num W.env D)
    (hl : ∀ x, D x ∈ Ico 1 (4*(W.N x).sqrt)) (hk : Num W.env I) (hi : ∀ x, I x < D x) :
    Stored W (fun x ↦ Machine.atKey (shelf ord wt (W.N x) (D x)) (I x)) := by
  refine ⟨?_,?_⟩
  · have a := Scan.load g hd (fun x ↦ (mem_Ico.mp (hl x)).2)
    apply Scan.format.eq (Scan.fetch a hk (fun x ↦ (hi x).le) true)
    intro x
    rw [shelfEq (hl x),Scan.cellEq _ (hi x)]
  · intro x
    rw [shelfEq (hl x)]
    simp only [Machine.atKey,Scan.weights,Machine.row,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
      dite_eq_left (hi x),Option.getD_some]
    exact stored _ _

end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
