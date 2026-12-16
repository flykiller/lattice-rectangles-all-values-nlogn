import FastPrepBookPos

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.slots Level.width Transfer.rep
  Direction.store Direction.table

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Lift
open Cells.Setup.Frame Transfer
variable {d D u₀ b l z : ℕ} {u' d' e' i' j' s' m' l' r' : α → ℕ}

structure Sizes (W : World α) (d' e' u' : α → ℕ) : Prop extends Cubes.Grid W where
  large : ∀ x, 2^32 ≤ W.N x
  down : Num W.env d'
  up : Num W.env e'
  prior : Num W.env u'
  bounds : ∀ x, 0 < u' x ∧ u' x ≤ d' x

theorem Sizes.extend (g : Sizes W d' e' u') (v : Extends U W q) :
    Sizes U (d' ∘ q) (e' ∘ q) (u' ∘ q) :=
  ⟨g.toGrid.extend v,fun y ↦ by rw [v.size]; exact g.large _,v.number g.down,
    v.number g.up,v.number g.prior,fun y ↦ g.bounds (q y)⟩

theorem rowEnd (hi : i < N.sqrt/d) :
    0 < d ∧ d ≤ N.sqrt ∧ (i+1)*d ≤ N.sqrt := by
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,Nat.div_zero] at hi
    omega
  have he := (Nat.le_div_iff_mul_le hd).mp hi
  exact ⟨hd,(Nat.le_mul_of_pos_left d (Nat.succ_pos i)).trans he,he⟩

theorem rowStep (h : Side) (hu : 0 < u₀ ∧ u₀ ≤ d) (hi : i < N.sqrt/d) :
    0 < step h d u₀ ∧ step h d u₀ ≤ N.sqrt := by
  obtain ⟨hd,hh,_⟩ := rowEnd hi
  cases h
  · exact ⟨hd,hh⟩
  · exact ⟨hd,hh⟩
  · exact ⟨hu.1,hu.2.trans hh⟩

theorem Sizes.job (g : Sizes W d' e' u') (h : Side) (hi : Num W.env i') (hj : Num W.env j')
    (ht : ∀ x, i' x < (W.N x).sqrt / d' x) :
    Charts.Job W (fun x ↦ rep (W.N x) (localSize (W.N x) (d' x)) (j' x))
      (fun x ↦ localSize (W.N x) (step h (d' x) (u' x)))
      (fun x ↦ start h (d' x) (e' x) (i' x)) (fun x ↦ stop h (d' x) (i' x)) := by
  have b := fun x ↦ rowStep h (g.bounds x) (ht x)
  refine ⟨⟨(Scale.sizes g.input g.root (Charts.sample g.toGrid g.down hj)).grid,
    Charts.localNum g.toGrid (stepNum h g.down g.prior),?_,g.large⟩,g.input,
    startNum h g.down g.up hi,stopNum h g.down hi,?_⟩
  · exact fun x ↦ (b x).1.trans_le (le_max_right _ _)
  · intro x
    have := (b x).2
    exact max_le (scaleFacts (g.large x)).1 (by omega)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
