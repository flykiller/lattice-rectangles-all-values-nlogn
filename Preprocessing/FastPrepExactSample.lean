import FastPrepReciprocal

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 230000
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

variable {i' j' k' : α → ℕ} {u₀ : α → Series.Fraction}

theorem shiftTimes (h : Shift (env W) n) (k : ℕ) :
    Shift (env W) (fun x ↦ n x * k) :=
  (h.val.pow k).eq (fun _ ↦ (pow_mul _ _ _).symm)

theorem rowScale (hn : Num W.env W.N) (k : ℕ) :
    Shift (env W) (fun x ↦ Catalogue.rowWidth k (W.N x)) := by
  have p := scale (number (hn.add (Num.const 2))) 1
  have a : Shift (env W) (fun x ↦ precision (W.N x)) :=
    p.val.eq (by intro; simp only [precision,mul_one])
  have b : Shift (env W) (fun x ↦ Catalogue.scale (W.N x)) :=
    (number (Scale.radius hn)).val.eq
      (by intro; simp only [Short.radius,Catalogue.scale,Nat.cast_pow,Nat.cast_ofNat])
  have l := (shiftTimes ((Shift.const 1).add b) k).add (Shift.const (Nat.clog 2 (2*k)))
  exact ((l.add (shiftTimes (a.add (Shift.const 3)) 2)).add (Shift.const 1)).add a

theorem encode (h : F (env W) u₀) (hb : Shift (env W) n) :
    V (env W) (fun x ↦ Catalogue.encodeQ (n x) (u₀ x)) :=
  ⟨(h.canonical.re.mul hb.val).round h.canonical.den,
    (h.canonical.im.mul hb.val).round h.canonical.den⟩

theorem encodeAt (h : F (env W) u₀) (hn : Num W.env W.N) (hk : Num W.env k')
    (p : Bool) (k : ℕ) :
    V (env W) (fun x ↦ CyclicRow.encodeAt k (W.N x) (k' x) p (u₀ x)) := by
  have ht : Z (env W) (fun x ↦ if p then (k' x:ℤ) else 1) := by
    cases p
    · exact Z.const 1
    · exact (number hk).val
  have hi : F (env W) (fun x ↦ Parts.integer (if p then (k' x:ℤ) else 1)) :=
    ⟨ht,Z.const 0,Z.const 1⟩
  exact encode (hi.product h) (rowScale hn k)

theorem sample (hn : Num W.env W.N) (ha : Num W.env n) (hb : ∀ x, n x ≤ precision (W.N x))
    (hi : Num W.env i') (hj : Num W.env j') (hk : Num W.env k') (t : Fin orders)
    (hd : l = 1 ∨ l = 2) (p : Bool) :
    V (env W) (fun x ↦ CyclicRow.encodeAt orders (W.N x) (k' x) p
      (CyclicRow.sample orders (W.N x) (n x) (i' x) (j' x) l (k' x) t.val)) := by
  have c := coords hn ha hb hi hj hk t
  have hc := fun x ↦ CyclicRow.coordEq (W.N x) (n x) (i' x) (j' x) (k' x) t
  have hp := fun x ↦ CyclicRow.denomPos (W.N x)
  rcases hd with rfl|rfl
  · exact encodeAt (first hn c (denom hn) hp Fixed.sizePos hc) hn hk p orders
  · exact encodeAt (second hn c (denom hn) hp Fixed.sizePos hc) hn hk p orders

end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
