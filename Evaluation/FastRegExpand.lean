import FastRegBasis
namespace Rectangles.Analysis.Digits.Fast.Regular
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Polynomial

theorem affinePower (x y : ℂ) (k : ℕ) :
    (Nodal.lin x y)^k =
      ∑ i ∈ range (k+1), C (y^i * x^(k-i) * (k.choose i:ℂ)) * Polynomial.X^i := by
  rw [Nodal.lin,add_comm,add_pow]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_pow,map_mul,map_mul,map_pow,map_pow,map_natCast]
  ring

theorem rowExpansion (N : ℕ) (w : Bool) (x y u t : ℂ) :
    Nodal.rowPoly w (growthR N) x y u t =
      ∑ k ∈ range orders, C (coeff N w k) * (Nodal.lin u t * (Nodal.lin x y)^k) := by
  apply Polynomial.funext
  intro z
  rw [Nodal.rowPoly,regularEq,eval_mul,eval_comp,eval_finsetSum,mul_sum,eval_finsetSum]
  refine sum_congr rfl ?_
  intro i _
  simp only [eval_mul,eval_pow,eval_X,eval_C]
  ring

noncomputable def inner (v : Array ℕ) (x y u t : ℂ) (k : ℕ) :=
  ∑ i ∈ range (k+1), (y^i * x^(k-i) * (k.choose i:ℂ)) *
    (u*(v.getD i 0:ℂ) + t*(v.getD (i+1) 0:ℂ))

theorem innerEq (v : Array ℕ) (x y u t : ℂ) (hk : k < n) :
    momentSum n v (Nodal.lin u t * (Nodal.lin x y)^k) = inner v x y u t k := by
  rw [affinePower,mul_sum,momentSeries,inner]
  refine sum_congr rfl ?_
  intro i hi
  rw [mul_left_comm,momentScale,momentLinear v u t ((mem_range.mp hi).trans_le hk)]

theorem polyEq (N : ℕ) (w : Bool) (v : Array ℕ) (x y u t : ℂ) :
    polyResult N w x y u t v =
      ∑ k ∈ range orders, coeff N w k * inner v x y u t k := by
  change momentSum orders v (Nodal.rowPoly w (growthR N) x y u t) = _
  rw [rowExpansion,momentSeries]
  exact sum_congr rfl fun k hk => by rw [momentScale,innerEq _ _ _ _ _ (mem_range.mp hk)]

end Rectangles.Analysis.Digits.Fast.Regular
