import FastPrepNodeSlow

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

open RadialNode
variable {t' : α → ℕ}

theorem scale (hn : Num W.env W.N) (hi : Num W.env i') :
    PointScale (env W) W.N (fun x ↦ Single.bits (i' x) (work (W.N x))) := by
  have t := (workUnit hn).add (move (Scale.unitOfExtra (hi.add (Num.const 1))))
  have d := (Num.const 2).mul hn
  have a := Scale.unitOfExtra (((Num.const 1).add d).add (Num.const 1))
  have b := Scale.unitOfExtra ((((Num.const 1).mul d).add d).add (Num.const 1))
  have c := Scale.unitOfExtra (((Num.const 2).mul d).mul d)
  exact ⟨t,move a,move b,move c⟩

theorem needUnit (h : Cubes.Grid W) :
    Shift (env W) (fun x ↦ need (W.N x) (work (W.N x))) :=
  ((scale h.input h.root).needed.add (Shift.const (extra 3))).add (Shift.const 2)

def saved (N i : ℕ) := (RadialNode.cache N (work N)).getD i 0

theorem atIndex (h : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x)
    (hi : Num W.env i') (ht : ∀ x, i' x ≤ (W.N x).sqrt) :
    V (env W) (fun x ↦ saved (W.N x) (i' x)) := by
  have ha : Num W.env (fun x ↦ Radial.index (W.N x) (i' x)) :=
    (((Num.const 2).mul (Scale.precisionAt h.input)).add (Num.const 69)).mul hi
  have hd : Num W.env (fun x ↦ Radial.den (W.N x)) := (Num.const 9).mul (Scale.denominator h.input)
  apply (Points.radial (needUnit h) (number ha) (number hd)
    (fun x ↦ Radial.indexLt (hl x) (ht x))).eq
  intro x
  rw [saved,RadialNode.cache,Single.columnEq _ _ _ (Nat.lt_succ_of_le (ht x))]
  rfl

theorem get (h : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x) (hi : Num W.env i') :
    V (env W) (fun x ↦ saved (W.N x) (i' x)) := by
  have t := atIndex h hl (hi.min h.root) (fun x ↦ min_le_right _ _)
  have he := (number h.root).val.lt (number hi).val
  apply (V.select he (V.const 0) t).eq
  intro x
  by_cases a : (W.N x).sqrt < i' x
  · rw [ite_eq_left (by exact_mod_cast a),saved,RadialNode.cache]
    rw [Array.getD,dite_eq_right (by rw [Single.makeColumn,Array.size_ofFn]; omega)]
  · have := le_of_not_gt a
    rw [ite_eq_right (by exact_mod_cast a),min_eq_left this]

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
