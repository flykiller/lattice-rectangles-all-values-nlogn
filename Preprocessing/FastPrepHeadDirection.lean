import FastPrepHeadChoice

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


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

namespace Head
open Line.Build Pages
variable {z : Build.Shape} {u : VecZ} {flip : Bool} {code : OrderCode} {z' : α → Build.Shape}
variable {u' : α → VecZ} {code' : α → OrderCode}
attribute [local irreducible] Words.boxBits Catalogue.weights Direction.table Direction.store

def orientCodec := Codec.vec.pair Codec.flag

theorem fixed : FixedWidth orientCodec 4 := FixedWidth.vec.pair FixedWidth.flag

namespace Data
theorem component (h : Data W C') (f : VecZ → ℤ)
    (hf : ∀ {β : Type} {U : World β} {v : β → VecZ}, V U.env v → Z U.env (fun x ↦ f (v x))) :
    Writer W (fun x ↦ [f (select (C' x)).1]) (fun x ↦ precision (W.N x)+1) := by
  apply Writer.mapOne (f := fun x ↦ (rank (C' x):ℤ)) h.slopeSearch.writer h.rankSmall
  intro β U q v hn
  exact hf ((h.extend v).choice hn)

theorem direction (h : Data W C') :
    Writer W (fun x ↦ orientCodec.pack (select (C' x))) (fun x ↦ precision (W.N x)) := by
  have a := h.component Prod.fst (fun u ↦ u.re)
  have b := h.component Prod.snd (fun u ↦ u.im)
  have c := (Fields.single (backwards h.chart.a h.chart.b)).writer
  apply ((a.append b).join c).rescale 6
  intro x _
  have := precisionPos (W.N x)
  omega

end Data
end Head
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
