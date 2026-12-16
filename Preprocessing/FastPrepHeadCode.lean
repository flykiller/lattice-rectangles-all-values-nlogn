import FastPrepHeadPage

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

def directionsFor (C : ChartZ) := Direction.table (2^(shape C).1) (2^(shape C).2)

def select (C : ChartZ) := Box.code C.s.A C.s.a C.s.b (directionsFor C)

def ordered (C : ChartZ) :=
  (Catalogue.arrange (2^(shape C).1) (2^(shape C).2) (select C)).toArray

def packet (C : ChartZ) : Level.Header :=
  ⟨shape C,Box.bounds C.s (select C) (ordered C)⟩

theorem mem (h : Fits N C) : select C ∈ orderCodes (2^(shape C).1) (2^(shape C).2) := by
  rw [select,h.first]
  exact (Direction.codeSpec ..).1

theorem actual (h : Fits N C) :
    Level.header N (Direction.store N Direction.table) C = packet C := by
  change Level.Header.mk (shape C)
      (Box.locate N (Direction.store N Direction.table) C.s (shape C) ((0,0),(0,0))).1 = _
  rw [Box.locate,page h.good]
  change Level.Header.mk (shape C) (Box.bounds C.s (select C) (Box.fetch C.s.A
    (Box.getKeys N (Atlas.page N (shape C)).pages ((0,0),(0,0))) (select C)).order) = _
  rw [h.first,points (mem h)]
  rfl

end Head
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
