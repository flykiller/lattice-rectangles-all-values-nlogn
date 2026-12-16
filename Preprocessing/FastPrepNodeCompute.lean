import FastPrepNodeBlock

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

noncomputable def answer (N t s d : ℕ) (w p : Bool) (v : Direct.Payload) :=
  RadialNode.newComputeQ (RadialNode.cache N (work N)) orders Build.Q id N t s d
    (work N) (Catalogue.rowWidth orders N) (Catalogue.sampleWidth orders N)
    (Catalogue.width orders Build.Q N) (LeafBank.keepWidth matrixBits orders N) w p
    (NodeEval.rows orders N) (RegData.vector N w) v

theorem compute (g : Data W t' s' m') (a : Codec.rowTables.view W (fun x ↦ queryRows (W.N x)))
    (v : Loaded W v') (w p : Bool) :
    F (env W) (fun x ↦ answer (W.N x) (t' x) (s' x) (m' x) w p (v' x)) := by
  have t := dispatch g a (v.job g.rat g.baseGrid) w p
  cases v with
  | leaf hl hd ha => exact t.plus (far g hl hd ha p)
  | @focus k u hk hu =>
    obtain ⟨b,c,z,tips,he,hb,hc,hz,_⟩ := hu
    have d := fullBox g hc hz w p
    apply (F.select (p := fun x ↦ b x = true) (scalar hb) (d.plus t) t).eq
    intro x
    simp only [he x]
    cases b x <;> rfl

theorem round {z : α → Series.Fraction} (a : Shift E n) (h : F E z) :
    V E (fun x ↦ NodeEval.rounded (n x) (z x)) := by
  have u := h.canonical
  exact ⟨(u.re.mul a.val).round u.den,(u.im.mul a.val).round u.den⟩

theorem evaluate (g : Data W t' s' m')
    (a : Codec.rowTables.view W (fun x ↦ queryRows (W.N x)))
    (v : Loaded W v') (w p : Bool) :
    V (env W) (fun x ↦ RadialNode.newInitEval (W.N x) (RegData.vector (W.N x))
      (W.N x) (t' x) w p (s' x) (m' x) (v' x)) := by
  apply (round (unit g.input) (compute g a v w p)).eq
  intro x
  rw [RadialNode.newInitEq]
  simp only [RadialNode.newMakeEval,Int.toNat_natCast,answer,work,Function.comp_id]

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
