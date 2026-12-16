import FastPrepPlanEntry

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.slots Level.width Transfer.localSize Transfer.rep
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

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

def indexTime (N d : ℕ) :=
  arrTime (N.sqrt/d) (arrTime (Level.slots N d) (precision N))

theorem emitIndex (g : Cubes.Grid W) (r : Pages.Aux.Ready W) (hl : ∀ x, 2^32 ≤ W.N x)
    (hd : Num W.env d') (he : Num W.env e') :
    Emits W (fun x ↦ Codec.indexes.pack
      (Level.index (W.N x) (d' x) (e' x) (table (W.N x))))
      (fun x ↦ indexTime (W.N x) (d' x)) := by
  unfold Level.index indexTime arrTime
  apply Emits.tabulate (Measured.array planWidth.measured (.flat .empty)) (g.root.div hd)
  intro β U q i v hi ht
  apply Emits.tabulate planWidth.measured (v.number (slots g hd))
  intro δ V' l j u hj _
  have s := u.trans v
  have t := job (g.extend s) (fun y ↦ by rw [s.size]; exact hl _)
    (s.number hd) (s.number he) (u.number hi) hj (fun y ↦ by rw [s.size]; exact ht _)
  have a := t.entry (r.extend s)
  unfold plan at a
  rw [show V'.N = fun y ↦ W.N (q (l y)) from funext s.size] at a
  exact a

theorem single (g : Cubes.Grid W) (r : Pages.Aux.Ready W)
    (hd : Num W.env d') (he : Num W.env e') :
    Emits W (fun x ↦ Codec.indexes.pack
      (Level.index (W.N x) (d' x) (e' x) (table (W.N x))))
      (fun x ↦ indexTime (W.N x) (d' x)) := by
  apply Emits.onLarge
  have v : Extends (big W) W Subtype.val := ⟨fun _ ↦ rfl,fun x ↦ x⟩
  exact emitIndex (g.extend v) (r.extend v) (fun x ↦ x.property) (v.number hd) (v.number he)

theorem indexMeasured : Measured Codec.indexes := Measured.plane planWidth.measured (.flat .empty)

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
