import FastPrepKeyPage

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

def blank : Box.PageZ := ⟨#[],#[]⟩
noncomputable def book (N : ℕ) := store N blank (page N)
noncomputable def total (N : ℕ) := shapeTime N (pageTime N)

theorem positive (N : ℕ) : 1 ≤ pageTime N := Nat.succ_pos _

theorem empty (W : World α) : Fields W (fun _ ↦ Codec.page.pack blank) :=
  Fields.single (Z.const 0)

theorem shape (r : Aux.Ready W) (hl : ∀ x, 2^32 ≤ W.N x)
    (hn : Num W.env W.N) (hi : Num W.env i') (hj : Num W.env j')
    (hi' : ∀ x, i' x < dimCount (W.N x)) (hj' : ∀ x, j' x < dimCount (W.N x)) :
    Emits W (fun x ↦ Codec.page.pack (slot (W.N x) blank (page (W.N x)) (i' x,j' x)))
      (fun x ↦ pageTime (W.N x)+1) := by
  have ha := powerAt hi hi'
  have hb := powerAt hj hj'
  have hh := Sorting.natLe ((ha.add (Num.const 1)).mul (hb.add (Num.const 1))) (limitAt hn)
  have ht : Z W.env (fun x ↦ if admitted (W.N x) (i' x,j' x) then 1 else 0) := by
    apply Z.eq hh
    intro x
    simp only [decide_eq_true_eq,admitted]
  apply Emits.cases (b := fun x ↦ admitted (W.N x) (i' x,j' x)) ht
  · intro β U q v h
    have hg : Grid U (fun y ↦ (i' (q y),j' (q y))) :=
      ⟨(v.number hn).eq (fun _ ↦ (v.size _).symm),v.number hi,v.number hj,
        v.number ha,v.number hb,fun y ↦ by
          rw [v.size]; exact member (hi' _) (hj' _) (h y)⟩
    have hu := emitPage hg (r.extend v) (fun y ↦ by rw [v.size]; exact hl _)
    rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hu
    apply hu.eq
    intro y
    rw [slot,ite_eq_left (h y)]
  · intro β U q _ h
    refine ((empty U).writer.emit.eq ?_).bound (fun y _ ↦ positive _)
    intro y
    rw [slot,ite_eq_right (h y)]

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
