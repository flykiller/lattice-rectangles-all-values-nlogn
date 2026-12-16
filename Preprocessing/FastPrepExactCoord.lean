import FastPrepExactSign

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 130000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


namespace Algebraic
open Nodal (orders)
variable {l : ℕ} {u v : Digits.Code} {x' y' : ℝ} {a' : α → PairZ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

variable {i' j' k' : α → ℕ}

theorem axis (hn : Num W.env W.N) (hi : Num W.env i') :
    Z (env W) (fun x ↦ 2*CyclicRow.axis (W.N x) (i' x)) :=
  scalar ((Z.const 2).mul (hi.val.sub ((Z.const 257).mul (Scale.radius hn).val)))

theorem denom (hn : Num W.env W.N) :
    Num (env W) (fun x ↦ CyclicRow.denom (W.N x)) :=
  number ((Num.const 256).mul (Scale.radius hn))

theorem direction (W : World α) (t : Fin orders) :
    Pair W (fun _ ↦ (CyclicRow.cosine orders t.val,CyclicRow.sine orders t.val)) := by
  have a := phase (W := W) (Num.const orders) (Num.const t.val) (fun _ ↦ Fixed.sizePos)
  have b := phase (W := W) (Num.const orders) (Num.const (orders-t.val)) (fun _ ↦ Fixed.sizePos)
  exact ⟨a.add b,(Generator.imag W).mul (b.sub a)⟩

theorem dyadic (ha : Num W.env n) (hb : ∀ x, n x ≤ precision (W.N x)) :
    Num (env W) (fun x ↦ 2^n x) :=
  number (Scale.shift ha ⟨1,fun x _ ↦ by rw [one_mul]; exact hb x⟩)

theorem coords (hn : Num W.env W.N) (ha : Num W.env n) (hb : ∀ x, n x ≤ precision (W.N x))
    (hi : Num W.env i') (hj : Num W.env j') (hk : Num W.env k') (t : Fin orders) :
    Pair W (fun x ↦ CyclicRow.coord orders (W.N x) (n x) (i' x) (j' x) (k' x) t.val) := by
  have v := Generator.num (dyadic ha hb)
  have c := direction W t
  have a := Generator.num ((number hk).mul (denom hn))
  exact ⟨a.add (v.mul ((integer (axis hn hi)).add c.re)),
    v.mul ((integer (axis hn hj)).add c.im)⟩

theorem factor (hn : Num W.env W.N) (k : ℕ) :
    Num (env W) (fun x ↦ CyclicRow.factor k (W.N x)) :=
  number ((((Num.const 2).mul (Scale.radius hn)).pow k).mul (Num.const (2*k)))
end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
