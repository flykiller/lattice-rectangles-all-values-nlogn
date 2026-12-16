import FastReadNested
import FastCalcFactory

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Codec
open Calc
variable {γ : Type} {d : Codec γ}

def fixed (d : Codec γ) (k : ℕ) : Codec (Fin k → γ) where
  pack v := d.arrayWords (Array.ofFn v)
  view W v := ∀ i, d.view W (fun x ↦ v x i)
  const W v i := d.const W (v i)
  pull h q i := d.pull (h i) q
  casesOnFlag h l r i := d.casesOnFlag h (l i) (r i)
  load := by
    intro α W v n h i
    have hi : ∀ x, i.val < (Array.ofFn (v x)).size := fun _ ↦ by
      rw [Array.size_ofFn]
      exact i.isLt
    apply d.eq (arrayGet h (Num.const i.val) hi)
    intro x
    rw [Array.getElem_ofFn]

def vecList := vec.array 0

def points : Codec Single.Bank :=
  (vecList.pair vecList).via (fun v ↦ (v.magnitudes,v.rotations))

def pillars : Codec Level.Powers := (unsigned.array 0).array #[]

noncomputable def column : Codec Words.Vector := vec.fixed Nodal.orders

noncomputable def stack : Codec Series.Store := (((column.array 0).array #[]).array #[]).array #[]

noncomputable def series : Codec Series.Tables :=
  (stack.pair stack).via (fun v ↦ (v.plain,v.weighted))

def scalars : Codec Center.Scales :=
  (vec.pair vec).via (fun v ↦ (v.first,v.second))

noncomputable def rowTables : Codec Level.RowTables :=
  ((series.pair series).pair (pillars.pair scalars)).via
    (fun v ↦ ((v.first,v.second),v.powers,v.kernel.weights))

theorem point {v : α → Single.Bank} {N s : α → ℕ} (h : points.view W v)
    (g : Grid W.env N s) (i : Num W.env n) : PointSource W.env N s n v := by
  have t : vec.ArrayView W (fun x ↦ (v x).magnitudes) := h.1
  have u : vec.ArrayView W (fun x ↦ (v x).rotations) := h.2
  exact ⟨t.getD i 0,u.getD ((g.sample.mul i).mod g.grid) 0⟩

theorem node {N : α → ℕ} {w : Bool}
    (h : column.view W (fun x ↦ RegularCount.nodeSamples Nodal.orders (N x) w)) :
    Nodes W.env N w := h

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
