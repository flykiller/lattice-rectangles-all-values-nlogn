import FastPrepNodeScales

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

theorem readPacket (g : Rational W.env n s' m') (l : LineData W.env R)
    (a : Shift (env W) a') (v : Codec.series.view W T) (p : Bool) (d : ℕ) :
    PacketData (env W) h' (fun x ↦
      (Center.fetch (Center.init (n x) (m' x) (a' x)) (n x) (s' x) (m' x)
        (R x) p d (T x)).data) := by
  simp only [Center.fetchEq]
  obtain ⟨hl,ha,hr⟩ := indices g l
  have z := g.ratio l
  have i := z.closest l.last
  exact ⟨number i,slowFraction (z.move i),fun x ↦ keyDen (n x) (s' x) (m' x) (R x),
    scalar hl,slowColumns (Codec.columns v ha),
    nearest (scalars g.slow a) g.slow (slowLine l) (number i) p d,
    slowColumns (Codec.columns v hr)⟩

structure RowSource (E : α → ι → ℤ) (h : Fin k → Fin orders) (A : α → Level.RowData) : Prop where
  powers : Calc.Powers E k (fun x ↦ (A x).powers)
  first : PacketData E h (fun x ↦ (A x).first)
  second : PacketData E h (fun x ↦ (A x).second)

theorem readRow (g : Data W t' s' m') (l : LineData W.env R)
    (v : Codec.rowTables.view W (fun x ↦ queryRows (W.N x))) (p : Bool) :
    RowSource (env W) (id : Fin orders → Fin orders) (fun x ↦
      NodeEval.rowData orders (W.N x) (s' x) (m' x) (work (W.N x)) p (R x)
        (NodeEval.rows orders (W.N x))) := by
  have a := workUnit g.input
  exact ⟨fun i hi ↦ number (Codec.powers (T := fun x ↦ (queryRows (W.N x)).powers)
    v.2.1 l.last orders i hi),
    readPacket (T := fun x ↦ (queryRows (W.N x)).first) g.rat l a v.1.1 p 1,
    readPacket (T := fun x ↦ (queryRows (W.N x)).second) g.rat l a v.1.2 p 2⟩

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
