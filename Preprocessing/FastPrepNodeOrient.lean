import FastPrepNodeGrid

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


namespace Node
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {d' e' i' j' s' m' l' r' a' b' c' : α → ℕ} {k' : ℕ}
variable {C' : α → ChartZ}

open Level
variable {h j : α → Level.Header} {T : α → Box.Store}

def rotated (N s d : ℕ) (C : ChartZ) :=
  Box.sq (Box.axisA N s d C) < Box.sq (Box.axisA N s d (transposeZ C))

instance rotatedDecidable (N s d : ℕ) (C : ChartZ) : Decidable (rotated N s d C) := by
  unfold rotated
  infer_instance

def pick (N s d : ℕ) (C : ChartZ) (h j : Level.Header) :=
  if rotated N s d C then j else h

theorem orientation (g : Rational W.env n s' m') (c : Chart W.env C')
    (a : Codec.header.view W h) (b : Codec.header.view W j) :
    Chart W.env (fun x ↦ Box.orient (n x) (s' x) (m' x) (C' x)) ∧
    Codec.header.view W (fun x ↦ pick (n x) (s' x) (m' x) (C' x) (h x) (j x)) := by
  have t := Route.transpose c
  have ht : Route.Test W (fun x ↦ rotated (n x) (s' x) (m' x) (C' x)) :=
    (Route.square (g.axis c.a c.j c.A)).lt (Route.square (g.axis t.a t.j t.A))
  exact ⟨Codec.chart.select (b := fun x ↦ rotated (n x) (s' x) (m' x) (C' x)) ht
    (v := fun x ↦ transposeZ (C' x)) (u := C') t c,
    Codec.header.select (b := fun x ↦ rotated (n x) (s' x) (m' x) (C' x)) ht b a⟩

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
