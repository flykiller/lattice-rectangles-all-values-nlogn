import FastPrepChartRange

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


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

theorem flat {C' : α → ChartZ} (h : Chart E C') :
    Flag E (fun x ↦ Strip.flat (C' x)) := by
  apply Z.eq (Sorting.flagOr (Sorting.natEq h.A (Num.const 0)) (Sorting.natEq h.B (Num.const 0)))
  intro x
  simp only [Strip.flat,Bool.or_eq_true,decide_eq_true_eq]

theorem fields (h : Chart (env W) C') :
    Values W (fun x ↦ Codec.chart.pack (C' x)) :=
  (((Values.single h.A.val).join (Values.single h.B.val)).join
    (Values.vector (z := fun x ↦ ((C' x).s.a,(C' x).s.b)) ⟨h.a,h.b⟩)).join
    ((Values.vector h.origin).join
      (Values.vector (z := fun x ↦ ((C' x).j,(C' x).k)) ⟨h.j,h.k⟩))

theorem chartWidth : FixedWidth Codec.chart 12 := by
  intro c
  rfl

theorem headerWidth : FixedWidth Codec.header 12 := by
  intro c
  rfl

theorem planWidth : FixedWidth Codec.plan 50 :=
  (FixedWidth.flag.pair (Leaves.fixedTips.pair
    (chartWidth.pair (headerWidth.pair headerWidth)))).via _

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
