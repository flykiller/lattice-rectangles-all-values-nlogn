import FastPrepSumStep

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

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

namespace Sums
variable {xs : List VecZ} {y : VecZ} {f' : VecZ → VecZ}
variable {src : α → List VecZ} {term : α → VecZ → VecZ}

theorem stream (hl : Num W.env (fun x ↦ (src x).length))
    (hw : Limited W (fun x ↦ Codec.vecList.pack (row (term x) (src x))))
    (hd : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < (src (q y)).length) →
      V U.env (fun y ↦ term (q y) (Ranks.point (src (q y)) (i y)))) :
    Stream W Codec.vec 0 (fun x ↦ row (term x) (src x)) (fun _ ↦ 1) := by
  refine ⟨(hl.add (Num.const 1)).eq (fun _ ↦ (size ..).symm),?_,?_,?_⟩
  · exact Limited.items hw
  · apply (Fields.vector (V.const 0)).writer.eq
    intro x
    rw [zero]
  · intro β U q i v hi ht g
    have hu : ∀ y, i y < (src (q y)).length := by
      intro y
      have hh := ht y
      rw [size] at hh
      omega
    have hg : V U.env (fun y ↦ (row (term (q y)) (src (q y))).getD (i y) 0) := g
    apply (Fields.vector (hg.add (hd v hi hu))).writer.eq
    intro y
    rw [next _ (hu y)]

theorem write (h : Stream W Codec.vec 0 (fun x ↦ row (term x) (src x)) (fun _ ↦ 1)) :
    Writer W (fun x ↦ Codec.vecList.pack (row (term x) (src x)))
      (fun x ↦ 5*((src x).length+1)+1) := by
  apply (h.writer FixedWidth.vec).bound
  intro x _
  rw [size]

end Sums
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
