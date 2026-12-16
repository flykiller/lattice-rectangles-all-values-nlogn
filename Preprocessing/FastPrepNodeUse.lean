import FastPrepNodeCompute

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

open Level Direct NodeEval
variable {v' : α → Direct.Payload} {z' : α → NearPacket} {t' : α → ℕ}
variable {u' : α → Leaf} {h' : α → Cache}
open Nodal (orders)

variable {w' : Bool}

structure Inputs (W : World α) (w : Bool) : Prop where
  rows : Packed W Codec.rowTables (fun x ↦ queryRows (W.N x))
  leaves : Packed W Codec.cache (fun x ↦ LeafBank.material (W.N x) w)
  boxes : Packed W Codec.boxes (fun x ↦ Charts.table (W.N x))

theorem Inputs.extend (h : Inputs W w') (v : Extends U W q) : Inputs U w' := by
  refine ⟨?_,?_,?_⟩
  · exact (h.rows.extend v).eq (fun y ↦ by rw [v.size])
  · exact (h.leaves.extend v).eq (fun y ↦ by rw [v.size])
  · exact (h.boxes.extend v).eq (fun y ↦ by rw [v.size])

structure Source (W : World α) (t m : α → ℕ) (w : Bool) : Prop
    extends Cubes.Grid W, Inputs W w where
  large : ∀ x, 2^32 ≤ W.N x
  origin : Num W.env t
  multiplier : Num W.env m
  positive : ∀ x, 0 < m x

def Known (W : World α) (t m : α → ℕ) (w p : Bool) (J : α → Line.Job) :=
  ∀ i, V (env W) (fun x ↦ RadialNode.nodes (W.N x) (t x) (m x) w p (J x) i)

theorem Source.read {J : α → Line.Job} (h : Source W t' m' w') (p : Bool)
    (hv : ∀ (s d : α → ℕ), Data W t' s d → Loaded W (fun x ↦
      Direct.loadAt (Direct.sources (W.N x)) (W.N x) (t' x) w' (s x) (d x) (J x))) :
    Known W t' m' w' p J := by
  intro i
  have g := sample h.toGrid h.large h.origin h.multiplier h.positive i
  unfold RadialNode.nodes Direct.gatherNodes
  exact evaluate g h.rows.view (hv _ _ g) w' p

theorem Source.whole (h : Source W t' m' w') (hl : Num W.env l') (hr : Num W.env r') (p : Bool) :
    Known W t' m' w' p (fun x ↦ .whole (l' x) (r' x)) :=
  h.read p (fun _ _ g ↦ Node.whole g.rat w' h.leaves.view hl hr)

theorem Source.focus (h : Source W t' m' w') (hk : Num W.env d')
    (v : Codec.plan.view W (fun x ↦ Level.prepare (W.N x) (Charts.table (W.N x))
      (t' x) (d' x) (l' x) (r' x))) (p : Bool) :
    Known W t' m' w' p (fun x ↦ .focused (d' x) (l' x) (r' x)) :=
  h.read p (fun _ _ g ↦ Node.focus (Scale.sizes h.input h.root g.numerator)
    g.denominator w' h.boxes.view hk v)

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
