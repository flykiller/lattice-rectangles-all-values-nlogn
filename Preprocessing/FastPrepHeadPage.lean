import FastPrepSearchProgram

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

theorem page (hz : z ∈ shapeCodes N) :
    Box.page (Direction.store N Direction.table) z = Atlas.page N z := by
  obtain ⟨hl,hh⟩ := Finset.mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hl
  have ha := Finset.mem_range.mp h₁
  have hb := Finset.mem_range.mp h₂
  rw [gridCard] at hh
  rw [← Atlas.actual,Box.page,Atlas.book,store,tabGet _ _ ha,tabGet _ _ hb]
  exact ite_eq_left (show admitted N z from hh)

theorem keyZero (N : ℕ) : ((0,0),(0,0)) ∈ keysZ N globalCap := by
  simp only [keysZ,alphabetZ,axisZ,Finset.mem_product,Finset.mem_Icc]
  omega

theorem points (hc : code ∈ orderCodes (2^z.1) (2^z.2)) :
    (Box.fetch (2^z.1) (Box.getKeys N (Atlas.page N z).pages ((0,0),(0,0))) code).order =
      (Catalogue.arrange (2^z.1) (2^z.2) code).toArray := by
  rw [Atlas.page,Box.getKeysEq _ (keyZero N)]
  let f := fun c : OrderCode ↦ Sums.record N z ((0,0),(0,0)) c.1 c.2
  change (Box.fetch _ (Box.fill _ _ f) _).order = _
  rw [Box.fetchEq f hc]
  rfl

end Head
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
