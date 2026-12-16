import FastPrepHeadData
import FastCellRanks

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

def rank (C : ChartZ) := Box.rank (Box.leSlope C.s.a C.s.b) (directionsFor C)

theorem index (C : ChartZ) : rank C-1 < (directionsFor C).size := by
  have hc : rank C ≤ (directionsFor C).size := Corner.rank _ _
  have hp : 0 < (directionsFor C).size := by rw [size]; positivity
  omega

theorem defaultEq {a : Array VecZ} (h : i < a.size) (u : VecZ) :
    a.getD i 0 = a.getD i u := by rw [getAt h,getAt h]

theorem Data.choice (h : Data W C') (hn : Num W.env (fun x ↦ rank (C' x))) :
    V W.env (fun x ↦ (select (C' x)).1) := by
  have hi := hn.sub (Num.const 1)
  have he := h.read hi (fun x ↦ index (C' x))
  have hp : V W.env (fun x ↦ (1,((C' x).s.A:ℤ)+1)) :=
    ⟨Z.const 1,h.chart.A.val.add (Z.const 1)⟩
  have hm : V W.env (fun x ↦ (1,-((C' x).s.A:ℤ)-1)) :=
    ⟨Z.const 1,h.chart.A.val.neg.sub (Z.const 1)⟩
  apply (V.select (h.chart.a.equal (Z.const 0)) hp
    (V.select (Sorting.natEq hn (Num.const 0)) hm he)).eq
  intro x
  simp only [select,Box.code,decide_eq_true_eq]
  rw [defaultEq (index (C' x)) (1,-((C' x).s.A:ℤ)-1)]
  rfl

theorem Data.rankSmall (h : Data W C') : W.Narrow (fun x ↦ (rank (C' x):ℤ)) := by
  obtain ⟨B,hB⟩ := (World.realize h.sizeNum.val).narrow
  exact ⟨B,fun x hx ↦ World.smallNatLe (hB x hx) (Corner.rank ..)⟩

end Head
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
