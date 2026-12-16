import FastArenaIndex

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc World SeriesWork Cells.Setup.Frame
namespace Arena
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
variable {A B : ℕ → Array VecZ} {f : α → VecZ}


/-- The factor 4 includes the loop bookkeeping, offsets and writes of both
    coordinates. Each item generator is compiled once. -/
theorem traversal (s : Num W.env (fun x ↦ (A (W.N x)).size))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < (A (U.N y)).size) →
      V U.env (fun y ↦ (A (U.N y)).getD (i y) 0)) :
    Writer W (fun x ↦ (column A).pack (W.N x)) (fun x ↦ 4*(A (W.N x)).size+1) := by
  apply Writer.each (e := Codec.vec) (A := fun x ↦ A (W.N x)) (t := fun _ ↦ 1)
    (deflt := 0) FixedWidth.vec s
  intro β U q i v hi hl
  have hh : ∀ y, i y < (A (U.N y)).size := by
    intro y
    rw [v.size]
    exact hl y
  have hr := step v hi hh
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hr
  exact (Fields.vector hr).writer

theorem computedArray (s : Num W.env (fun x ↦ (A (W.N x)).size))
    (hs : ∀ N, 2^32 ≤ N → (A N).size ≤ k*N)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < (A (U.N y)).size) →
      V U.env (fun y ↦ (A (U.N y)).getD (i y) 0)) :
    Tapes.Makes W (column A) := by
  apply Tapes.Makes.ofLinear (k := 4*k+1)
  apply (traversal s step).emit.bound
  intro x hn
  rw [Nat.add_mul,Nat.mul_assoc]
  have := hs _ hn
  omega

theorem Recipe.array (h : Recipe d) (b : BSize.Family (Codec.vec.array 0) A)
    (hs : ∀ N, 2^32 ≤ N → (A N).size ≤ k*N)
    (size : ∀ {β : Type} {U : World β}, Cubes.Grid U → Tapes.Present U d →
      Num U.env (fun y ↦ (A (U.N y)).size))
    (step : ∀ {β : Type} {U : World β} {i : β → ℕ}, Cubes.Grid U → Tapes.Present U d →
      Num U.env i → (∀ y, i y < (A (U.N y)).size) →
      V U.env (fun y ↦ (A (U.N y)).getD (i y) 0)) :
    Recipe (d.both (column A)) := by
  apply h.next (columnBound b hs)
  intro β U g t
  exact computedArray (size g t) hs (fun v hi hl ↦ step (g.extend v) (t.extend v) hi hl)

theorem Recipe.gather (h : Recipe (column A)) (b : BSize.Family (Codec.vec.array 0) B)
    (hs : ∀ N, 2^32 ≤ N → (B N).size ≤ k*N)
    (he : ∀ N, (B N).size = (A N).size)
    (index : ℕ → ℕ → ℕ)
    (hi : ∀ {β : Type} {U : World β} {i : β → ℕ}, Cubes.Grid U →
      Num U.env i → Num U.env (fun y ↦ index (U.N y) (i y)))
    (eq : ∀ N i, i < (B N).size → (B N).getD i 0 = (A N).getD (index N i) 0) :
    Recipe ((column A).both (column B)) := by
  apply h.array b hs
  · intro β U _ t
    exact (access t).size.eq (fun y ↦ (he _).symm)
  · intro β U i g t u l
    exact (indexed t (hi g u)).eq (fun y ↦ (eq _ _ (l y)).symm)

end Arena
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
