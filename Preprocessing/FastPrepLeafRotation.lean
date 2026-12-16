import FastPrepLeafSource

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 165000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

variable {u' : α → Digits.Code} {c : α → ℝ}

theorem phaseDigit (h : Generator W u') (hb : Shift (env W) n)
    (hu : ∀ x, CyclicRow.Exact orders (u' x) (2*c x)) (hx : ∀ x, |c x| ≤ 1) :
    Z (env W) (fun x ↦ LeafBank.digit orders (n x) (u' x)) := by
  have p : Num (env W) (fun x ↦ 2^n x) :=
    hb.val.eq (by intro; simp only [Nat.cast_pow,Nat.cast_ofNat])
  have ht := h.mul (Generator.num p)
  apply (Algebraic.Rounding.compute ht (Generator.num (Num.const 2)) p orders).eq
  intro x
  have hs : |2*c x*((2^n x:ℕ):ℝ)/(2:ℕ)| ≤ ((2^n x:ℕ):ℝ) := by
    rw [show 2*c x*((2^n x:ℕ):ℝ)/(2:ℕ) = c x * 2^n x by push_cast; ring,
      abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n x)]
    push_cast
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hx x)
      (by positivity : (0:ℝ) ≤ 2^n x)
  exact Algebraic.Rounding.equal Fixed.sizePos
    ((hu x).times (CyclicRow.natural orders _)) (CyclicRow.natural orders 2)
    (by norm_num) hs

theorem phaseAt (h : Shift (env W) n) (d i : ℕ) :
    V (env W) (fun x ↦ LeafBank.phaseAt orders (n x) d i) := by
  let j : Fin orders := ⟨(orders-(i*d)%orders)%orders,Nat.mod_lt _ Fixed.sizePos⟩
  have ht := Algebraic.direction W j
  have hm : ‖root orders ^ j.val‖ = 1 := by
    rw [norm_pow,(CyclicRow.primitiveRoot Fixed.sizePos).norm'_eq_one Fixed.sizePos.ne',one_pow]
  exact ⟨phaseDigit ht.re h (fun _ ↦ CyclicRow.cosineEq j.isLt)
      (fun _ ↦ (Complex.abs_re_le_norm _).trans_eq hm),
    phaseDigit ht.im h (fun _ ↦ CyclicRow.sineEq j.isLt)
      (fun _ ↦ (Complex.abs_im_le_norm _).trans_eq hm)⟩

theorem rotation (g : Cubes.Grid W) (d : ℕ) (t : Fin orders) :
    V (env W) (fun x ↦ LeafBank.readPhase orders
      (LeafBank.phases orders (phaseBits (W.N x))) d t) := by
  apply (phaseAt (phases g) 1 ((t.val*d)%orders)).eq
  intro x
  simp only [LeafBank.readPhase,LeafBank.phases,tabGet _ _ (Nat.mod_lt _ Fixed.sizePos)]

end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
