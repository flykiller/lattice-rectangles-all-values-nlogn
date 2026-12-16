import FastPrepReduceView
import FastChartBound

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

theorem span (ha : Scalar L a₀) (hd : Scalar L D₀) (hm : Scalar L m)
    (hD : 0 < D₀) (hp : 0 < m) (i : ℕ) :
    Bounded (7*L+10) (state a₀ D₀ m i).u ∧ Bounded (7*L+10) (state a₀ D₀ m i).v := by
  have ho : Scalar 0 1 := by unfold Scalar Width.Small; decide
  have hu : Bounded 0 (0,-1) := ⟨scalarZero _,scalarNeg ho⟩
  have hv : Bounded 0 (1,0) := ⟨ho,scalarZero _⟩
  have h := reduceWidth ha hD hp i
    ((le_abs_self _).trans (normWidth ha hd hm hu))
    ((le_abs_self _).trans (normWidth ha hd hm hv))
  rw [← same] at h
  exact ⟨h.1.up (by omega),h.2.up (by omega)⟩

theorem Data.width (h : Data (env W) a' D' m') (hc : Num (env W) d) :
    ∃ B, ∀ x, 2^32 ≤ W.N x →
      Scalar (B*precision (W.N x)) (a' x) ∧ Scalar (B*precision (W.N x)) (D' x) ∧
      Scalar (B*precision (W.N x)) (m' x) ∧ Scalar (B*precision (W.N x)) (d x) := by
  obtain ⟨A,u⟩ := (realize h.slope).narrow
  obtain ⟨B,v⟩ := (realize h.scale).narrow
  obtain ⟨C,y⟩ := (realize h.size.val).narrow
  obtain ⟨D,z⟩ := (realize hc.val).narrow
  refine ⟨A+B+C+D,?_⟩
  intro x hx
  have ha : Scalar (A*precision (W.N x)) (a' x) := u x hx
  have hb : Scalar (B*precision (W.N x)) (D' x) := v x hx
  have hm : Scalar (C*precision (W.N x)) (m' x) := y x hx
  have hc' : Scalar (D*precision (W.N x)) (d x) := z x hx
  simp only [Nat.add_mul]
  exact ⟨ha.up (by omega),hb.up (by omega),hm.up (by omega),hc'.up (by omega)⟩

end Reduction
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
