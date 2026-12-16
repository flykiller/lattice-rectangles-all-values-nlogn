import FastPrepReduceRow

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


namespace Reduction
open TransferWidth (Scalar)
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' d : α → ℕ}
variable {a₀ D₀ : ℤ} {u₀ v₀ : VecZ} {L H : ℕ}

theorem Data.begin (h : Data E a' D' m') (hc : Num E d) (j : Fin 9) :
    Z E (fun x ↦ row a' D' m' d x 0 j) := by
  fin_cases j
  · exact hc.val
  · exact h.slope
  · exact h.scale
  · exact h.size.val
  · exact Z.const 0
  · exact Z.const (-1)
  · exact Z.const 1
  · exact Z.const 0
  · exact Z.const 0

theorem advance (a D : α → ℤ) (m d : α → ℕ) (j : Fin 9) :
    Z (line d (row a D m d)) (fun y ↦ row a D m d y.1 (y.2.val+1) j) := by
  let E := line d (row a D m d)
  have read := fun j ↦ Z.input (E := E) j
  have hc : Num E (fun y ↦ d y.1-y.2.val) := read 0
  have h : Data E (fun y ↦ a y.1) (fun y ↦ D y.1) (fun y ↦ m y.1) :=
    ⟨read 1,read 2,read 3⟩
  have v : View E (fun y ↦ state (a y.1) (D y.1) (m y.1) y.2.val) :=
    ⟨⟨read 4,read 5⟩,⟨read 6,read 7⟩,read 8⟩
  have u : View E (fun y ↦ state (a y.1) (D y.1) (m y.1) (y.2.val+1)) := by
    simp only [step]
    exact h.tick v
  fin_cases j
  · have t : Num E (fun y ↦ d y.1-(y.2.val+1)) :=
      (hc.sub (Num.const 1)).eq (by intro; rw [Nat.sub_sub])
    exact t.val
  · exact read 1
  · exact read 2
  · exact read 3
  · exact u.left.re
  · exact u.left.im
  · exact u.right.re
  · exact u.right.im
  · exact u.done

theorem Data.run (h : Data (env W) a' D' m') (hc : Num (env W) d)
    (hs : Scale.Sized W d) (hd : ∀ x, 0 < D' x) (hm : ∀ x, 0 < m' x) :
    View (env W) (fun x ↦ state (a' x) (D' x) (m' x) (d x)) := by
  have r := iterate (S := row a' D' m' d) hs (fun _ _ ↦ rfl)
    (h.small hc hd hm) (h.begin hc) (advance a' D' m' d)
  exact ⟨⟨r 4,r 5⟩,⟨r 6,r 7⟩,r 8⟩

end Reduction
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
