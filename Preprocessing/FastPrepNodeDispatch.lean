import FastPrepNodeRow

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 188000
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Direction.table Direction.store Direction.computed Catalogue.bank Level.prepare
  Direct.bits RadialNode.nodes RegData.vector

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

open Series NodeEval
variable {t' : α → ℕ} {R : α → Row} {S : α → Center.Scales} {T : α → Series.Tables}
variable {h' : Fin k → Fin Nodal.orders} {v' : α → Series.Packet}
open Nodal (orders)

variable {A : α → Level.RowData} {u' : α → Fin k → VecZ} {P' : α → Array ℕ}
variable {e'' : α → ℕ}

noncomputable def piece (N s d : ℕ) (w p : Bool) (j : Level.Job) :=
  RadialNode.newJobQ (RadialNode.cache N (work N)) orders id N s d
    (Catalogue.rowWidth orders N) (work N) (Catalogue.sampleWidth orders N)
    w p (NodeEval.rows orders N) (RegData.vector N w) j

theorem dispatch {j' : α → Level.Job} (g : Data W t' s' m')
    (v : Codec.rowTables.view W (fun x ↦ queryRows (W.N x)))
    (h : Route.JobView W j') (w p : Bool) :
    F (env W) (fun x ↦ piece (W.N x) (s' x) (m' x) w p (j' x)) := by
  obtain ⟨on,b,i,r,he,ha,hb,hi,hr⟩ := h
  have t := F.select (p := fun x ↦ b x = true) (scalar hb) (fullRow g hr v w p) (one g hi w p)
  apply (F.select (p := fun x ↦ on x = true) (scalar ha) t (F.const ⟨0,0,1⟩)).eq
  intro x
  rw [he x]
  cases on x <;> cases b x <;> rfl

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
