import FastPrepLiftSum

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.slots Level.width Transfer.localSize Transfer.rep
  Direction.store Direction.table

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Lift
open Cells.Setup.Frame Transfer
variable {d D u₀ b l z : ℕ} {u' d' e' i' j' s' m' l' r' : α → ℕ}

variable {ι : Type} {E : α → ι → ℤ}
variable {v' z' : α → VecZ} {A : α → NodesZ} {b' : α → ℕ}

theorem projection (h : ∀ i, V E (fun x ↦ A x i)) (w : Transfer.Weights) :
    V E (fun x ↦ Transfer.dot w (A x)) :=
  V.sum (u := fun x i ↦ Transfer.scaled (A x i) (w.num i))
    (fun i ↦ (h i).scaled (Z.const (w.num i)))

theorem dyadic {F' : α → Series.Fraction} (b : Shift E b') (h : F E F') :
    V E (fun x ↦ Transfer.roundAt (b' x) (F' x)) := by
  have t := ((h.re.pow 2).add (h.im.pow 2)).mul (b.val.pow 2)
  have f := (h.den.pow 2).lt t
  have g : V E (fun x ↦ (Fixed.nearest ((F' x).re*2^b' x) (F' x).den,
      Fixed.nearest ((F' x).im*2^b' x) (F' x).den)) :=
    ⟨(h.re.mul b.val).round h.den,(h.im.mul b.val).round h.den⟩
  apply (V.select f g (V.const 0)).eq
  intro x
  simp only [Transfer.roundAt,Transfer.smallAt,decide_eq_true_eq,← not_lt,ite_not]

theorem coefficient (h : ∀ i, V E (fun x ↦ A x i))
    (b : Shift E b') (c : Shift E n) (w : ℕ → Transfer.Weights) (j : ℕ) :
    V E (fun x ↦ Transfer.compute w (b' x) (n x) (A x) j) :=
  dyadic c (F.ratio (projection h (w j)) b.val (Num.const (w j).den))

theorem fitted (h : ∀ i, V (env W) (fun x ↦ A x i)) (g : Num W.env W.N)
    (j : Transfer.I) : V (env W) (fun x ↦ (Transfer.fit Transfer.line
      (Direct.bits (W.N x)) (coeffBits (W.N x)+2) (A x)).getD j.val 0) := by
  have t := (Node.move (Scale.coeffUnit g)).add (Shift.const 2)
  apply (coefficient h (Node.unit g) t Transfer.line j.val).eq
  intro x
  simp only [Transfer.fit,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left j.isLt,
    Option.getD_some]

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
