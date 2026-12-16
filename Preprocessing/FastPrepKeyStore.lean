import FastPrepKeySlot

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

variable {s : Build.Shape} {u : VecZ} {flip : Bool}
attribute [local irreducible] Words.boxBits Words.boxSigned Catalogue.weights
  Direction.store Direction.table

variable {key : Key}
attribute [local irreducible] Catalogue.marked Catalogue.arrange Build.code
  Sums.record Sums.budget
namespace Atlas

theorem emitBook (r : Aux.Ready W) (hn : Num W.env W.N) (hl : ∀ x, 2^32 ≤ W.N x) :
    Emits W (fun x ↦ Codec.boxes.pack (book (W.N x))) (fun x ↦ total (W.N x)) := by
  have h := dimAt hn
  unfold book store total shapeTime
  apply Emits.tabulate (Measured.page.array blank) h
  intro β U q i v hi hi'
  apply Emits.tabulate Measured.page (v.number h)
  intro δ V' l j u hj hj'
  have t := u.trans v
  have hn' := (t.number hn).eq (m := V'.N) (fun _ ↦ (t.size _).symm)
  have hh := shape (r.extend t) (fun x ↦ by rw [t.size]; exact hl _) hn' (u.number hi) hj
    (fun x ↦ by rw [t.size]; exact hi' _) (fun x ↦ by rw [t.size]; exact hj' _)
  rw [show V'.N = fun y ↦ W.N (q (l y)) from funext t.size] at hh
  exact hh

theorem emit (r : Aux.Ready W) (hn : Num W.env W.N) :
    Emits W (fun x ↦ Codec.boxes.pack (book (W.N x))) (fun x ↦ total (W.N x)) := by
  apply Emits.onLarge
  have v : Extends (big W) W Subtype.val := ⟨fun _ ↦ rfl,fun x ↦ x⟩
  exact emitBook (r.extend v) (v.number hn) (fun x ↦ x.property)

theorem size (N : ℕ) : (Codec.boxes.pack (book N)).length ≤ total N := by
  apply le_trans (tabSize (e := Codec.page.array blank)
    (K := arrTime (dimCount N) (pageTime N+1)) ?_) (sizeLeTime ..)
  intro i
  apply le_trans (tabSize (e := Codec.page) (K := pageTime N+1) ?_) (sizeLeTime ..)
  intro j
  unfold slot
  split
  · exact (pageSize ‹_›).trans (Nat.le_succ _)
  · exact Nat.succ_pos _

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
