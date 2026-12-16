import FastLedgerWindowsRead
import FastPanelWire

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

def Flag (W : World α) (P : α → Prop) [∀ x, Decidable (P x)] :=
  Z W.env (fun x ↦ if P x then 1 else 0)

namespace Flag
variable [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]

theorem val (h : Flag W P) : Z W.env (fun x ↦ if P x then 1 else 0) := h

theorem eq (h : Flag W P) (e : ∀ x, P x ↔ Q x) : Flag W Q :=
  h.val.eq (fun x ↦ by simp only [e x])

theorem extend (h : Flag W P) (v : Extends U W q) : Flag U (fun y ↦ P (q y)) :=
  v.scalar h.val

theorem fixed (p : Prop) [Decidable p] : Flag W (fun _ ↦ p) := Z.const (if p then 1 else 0)

theorem both (h : Flag W P) (g : Flag W Q) : Flag W (fun x ↦ P x ∧ Q x) :=
  (Z.select h.val g.val (Z.const 0)).eq (fun x ↦ by by_cases hp : P x <;> simp [hp])

theorem either (h : Flag W P) (g : Flag W Q) : Flag W (fun x ↦ P x ∨ Q x) :=
  (Z.select h.val (Z.const 1) g.val).eq (fun x ↦ by by_cases hp : P x <;> simp [hp])

theorem opposite (h : Flag W P) : Flag W (fun x ↦ ¬P x) :=
  (Z.select h.val (Z.const 0) (Z.const 1)).eq (fun x ↦ by by_cases hp : P x <;> simp [hp])

theorem lt (hi : Num W.env I) (hj : Num W.env J) : Flag W (fun x ↦ I x < J x) :=
  Codec.testLt hi hj

theorem le (hi : Num W.env I) (hj : Num W.env J) : Flag W (fun x ↦ I x ≤ J x) :=
  (lt hi (hj.add (Num.const 1))).eq (fun _ ↦ Nat.lt_succ_iff)

theorem equal (hi : Num W.env I) (hj : Num W.env J) : Flag W (fun x ↦ I x = J x) :=
  (hi.val.equal hj.val).eq (fun _ ↦ by simp)

theorem divides (hi : Num W.env I) (hj : Num W.env J) : Flag W (fun x ↦ I x ∣ J x) :=
  (equal (hj.mod hi) (Num.const 0)).eq (fun _ ↦ Nat.dvd_iff_mod_eq_zero.symm)

theorem choose (h : Flag W P) (a : Panel.Wire W u) (b : Panel.Wire W v) :
    Panel.Wire W (fun x ↦ if P x then u x else v x) := by
  refine ⟨(Num.select h.val a.bound b.bound).eq ?_,?_⟩
  · intro x; by_cases hp : P x <;> simp only [hp,ite_true,ite_false]
  · intro k hk
    exact (V.select h.val (a.eval k hk) (b.eval k hk)).eq (fun x ↦ by
      by_cases hp : P x <;> simp only [hp,ite_true,ite_false])

end Flag
end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
