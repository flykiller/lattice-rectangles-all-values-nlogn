import FastPrepReduceSize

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

def row (a D : α → ℤ) (m d : α → ℕ) (x : α) (i : ℕ) : Fin 9 → ℤ :=
  let s := state (a x) (D x) (m x) i
  ![↑(d x-i),a x,D x,↑(m x),s.u.1,s.u.2,s.v.1,s.v.2,if s.done then 1 else 0]

theorem flagSmall (b : Bool) (k : ℕ) : Width.Small k (if b then 1 else 0) := by
  cases b
  · exact scalarZero _
  · exact (show Scalar 0 1 by unfold Scalar Width.Small; decide).up (Nat.zero_le _)

theorem Data.small (h : Data (env W) a' D' m') (hc : Num (env W) d)
    (hd : ∀ x, 0 < D' x) (hm : ∀ x, 0 < m' x) :
    ∃ B, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ d x, ∀ j,
      Width.Small (B*precision (W.N x)) (row a' D' m' d x i j) := by
  obtain ⟨B,hB⟩ := h.width hc
  refine ⟨7*B+10,?_⟩
  intro x hx i _ j
  obtain ⟨a,b,c,t⟩ := hB x hx
  obtain ⟨u,v⟩ := span a b c (hd x) (hm x) i
  have he : 7*(B*precision (W.N x))+10 ≤ (7*B+10)*precision (W.N x) := by
    have := precisionPos (W.N x)
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have hg : B*precision (W.N x) ≤ (7*B+10)*precision (W.N x) := by omega
  fin_cases j
  · exact World.smallNatLe (t.up hg) (Nat.sub_le _ _)
  · exact a.up hg
  · exact b.up hg
  · exact c.up hg
  · exact u.1.up he
  · exact u.2.up he
  · exact v.1.up he
  · exact v.2.up he
  · exact flagSmall _ _

end Reduction
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
