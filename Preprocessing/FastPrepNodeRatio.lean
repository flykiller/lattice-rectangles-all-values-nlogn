import FastPrepNodeWave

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

theorem Rational.phase (h : Rational E n s' m') (i : Num E i') (v : Z E f) :
    V E (fun x ↦ Series.rawPhase (n x) (s' x) (m' x) (i' x) (f x)) :=
  ⟨((i.val.mul (((Z.const 2).mul h.precision.val).add (Z.const 69))).mul h.den.val).neg,
    (((h.sample.val.mul i.val).sub (v.mul h.den.val)).mul (Z.const 9)).mul h.modulus⟩

theorem Rational.ratio (g : Rational E n s' m') (l : LineData E R) :
    F E (fun x ↦ Series.ratio (n x) (s' x) (m' x) (R x)) :=
  F.ratioZ (g.phase l.start l.base) (g.phase l.step l.delta)

theorem nearest (t : Scales E S) (h : Rational E n s' m') (l : LineData E R)
    (i : Num E i') (p : Bool) (d : ℕ) :
    V E (fun x ↦ Center.nearestTerm (S x) (n x) (s' x) (m' x) (R x) p d (i' x)) := by
  have j := l.index i
  have v := (h.phase j (l.base.add (l.delta.mul i.val))).component d
  cases p
  · exact (t.choose d).divideRound v (Num.const 1) (Num.const 1)
  · exact (t.choose d).divideRound v j h.root

theorem keyDen (N s d : ℕ) (r : Row) : 0 ≤ (request N s d r).offset.den := by
  unfold request Series.ratio Series.move Series.ratioZ
  dsimp only
  positivity

theorem indices (a : Rational W.env n s' m') (t : LineData W.env R) :
    let j := fun x ↦ request (n x) (s' x) (m' x) (R x)
    Z W.env (fun x ↦ 2^levelIndex (j x).offset) ∧
    Codec.Index W (fun x ↦ (j x).left) ∧ Codec.Index W (fun x ↦ (j x).right) := by
  have u := a.ratio t
  have v := u.closest t.last
  have z := u.move v
  exact ⟨(Route.level z).2,Route.locateIndex a.toGrid z.opposite v,
    Route.locateIndex a.toGrid z (t.last.sub v)⟩

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
