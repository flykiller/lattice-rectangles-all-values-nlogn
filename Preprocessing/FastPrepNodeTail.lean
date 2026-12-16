import FastPrepNodeDispatch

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

theorem Rational.rate (h : Rational E n s' m') :
    F E (fun x ↦ rateQ (n x) (s' x) (m' x)) :=
  ⟨((Z.const 9).mul h.sample.val).mul h.grid.val,
    (((Z.const 2).mul h.precision.val).add (Z.const 69)).mul h.den.val,
    ((Z.const 9).mul h.grid.val).mul h.den.val⟩

theorem coords (h : Rational E n s' m') (l : Num E l') :
    F E (fun x ↦ (xy (n x) (s' x) (m' x) (l' x)).1) ∧
    F E (fun x ↦ (xy (n x) (s' x) (m' x) (l' x)).2) := by
  have z := h.sample.val.mul l.val
  have a := (h.rate.product (F.integer l.val)).minus (F.integer (z.round h.den.val))
  have b := (h.rate.minus (F.integer (h.sample.val.round h.den.val))).product (F.integer h.width.val)
  let t := fun x ↦ Short.key (n x) (s' x) (m' x) (l' x)
  have c : V E (fun x ↦ (t x).1) := ⟨h.horizontal z (Num.const 1),h.toGrid.vertical l⟩
  have d : V E (fun x ↦ (t x).2) := ⟨h.horizontal h.sample.val h.width,h.toGrid.vertical h.width⟩
  exact ⟨h.toGrid.localZ a c,h.toGrid.localZ b d⟩

theorem tail (g : Rational W.env n s' m') (l : Num W.env l') (i : Num W.env i')
    (h : Codec.leaf.view W u') (hb : Shift W.env b') (k : ℕ) (p : Bool) :
    F W.env (fun x ↦ leafQ k (n x) (s' x) (m' x) (l' x) (i' x) (b' x) p (u' x)) := by
  obtain ⟨u,v⟩ := coords g l
  unfold leafQ
  dsimp only
  apply F.sum
  intro d hd
  apply F.sum
  intro j hj
  have t := Codec.two (d := Codec.vecList.pair Codec.vecList) (a := (#[],#[]))
    (T := fun x ↦ (u' x).cells) h.2 (Num.const d) (Num.const j) (#[],#[])
  let z := fun x ↦ fetchPair (u' x) d j
  have a : Codec.vecList.view W (fun x ↦ (z x).1) := t.1
  have b : Codec.vecList.view W (fun x ↦ (z x).2) := t.2
  exact (blend u v d j).product (g.toGrid.decode
    (z := fun x ↦ ((z x).1.getD (i' x) 0,(z x).2.getD (i' x) 0)) l hb.val p
    (Codec.atIndex (d := Codec.vec) (e := 0) a i 0) (Codec.atIndex (d := Codec.vec) (e := 0) b i 0))

theorem far (g : Data W t' s' m') (l : Num W.env l') (i : Num W.env i')
    (h : Codec.leaf.view W u') (p : Bool) :
    F (env W) (fun x ↦ leafQ orders (W.N x) (s' x) (m' x) (l' x) (i' x)
      (LeafBank.keepWidth matrixBits orders (W.N x)) p (u' x)) :=
  slowFraction (tail g.rat l i h (Scale.scalars g.input g.root).2.1 orders p)

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
