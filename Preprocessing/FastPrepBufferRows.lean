import FastPrepBufferMetric

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 186000

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

variable {δ : Type} {d : Codec δ} {a' : α → γ} {b' : α → δ} {deflt : γ}

namespace Buffer
variable {zs : α → List ℤ} {b : α → ℕ} {l : ℕ}

variable {b' : α → ℕ} {u' : γ → ℕ} {v' : δ → ℕ}

theorem Fold.first (h : Fold e u' k) (d : Codec δ) :
    Fold (e.pair d) (fun x ↦ u' x.1) k := by
  refine ⟨fun g ↦ h.narrow g.split.1,?_⟩
  intro α W x g
  apply (h.build g.split.1).bound
  intro a _
  rw [Codec.pairLength]
  omega

open Nodal (orders)

theorem powers : Fold Codec.pillars (Online.square id) 4 := by
  have a : Fold Codec.unsigned id 0 := scalar (fun s ↦ s.view)
  exact a.plane 0

theorem charge : Fold Codec.column (fun v ↦ Interp.charge orders (v ∘ id)) 0 := by
  apply scalar
  intro α W x s
  apply Column.charge (h := id) (z := x)
  exact s.view

theorem series : Fold Codec.stack (Online.seriesCap orders id) 8 :=
  (charge.plane 0).plane #[]

def readTables (r : Level.RowTables) :=
  ((r.first,r.second),r.powers,r.kernel.weights)

theorem rowPowers :
    Fold Codec.rowTables (fun v ↦ Online.square id v.powers) 4 :=
  ((powers.first Codec.scalars).second (Codec.series.pair Codec.series)).via readTables

def tail (b : Bool) (x : Series.Tables) := if b then x.weighted else x.plain

theorem table (b : Bool) :
    Fold Codec.series (fun x ↦ Online.seriesCap orders id (tail b x)) 8 := by
  cases b
  · exact (series.first Codec.stack).via (fun v : Series.Tables ↦ (v.plain,v.weighted))
  · exact (series.second Codec.stack).via (fun v : Series.Tables ↦ (v.plain,v.weighted))

def chooseRow (t : Bool) (r : Level.RowTables) := if t then r.second else r.first

noncomputable def rowCharge (t b : Bool) (r : Level.RowTables) :=
  Online.seriesCap orders id (tail b (chooseRow t r))

theorem rowSeries (t b : Bool) : Fold Codec.rowTables (rowCharge t b) 8 := by
  cases t
  · exact (((table b).first Codec.series).first (Codec.pillars.pair Codec.scalars)).via readTables
  · exact (((table b).second Codec.series).first (Codec.pillars.pair Codec.scalars)).via readTables

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
