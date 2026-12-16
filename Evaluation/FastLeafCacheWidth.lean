import FastLeafBound
import FixedWidth
import FastLevelAccess
import FastBundleInputs

namespace Rectangles.Analysis.Digits.Fast
namespace WidthProof
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N n l d j : ℕ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  LeafBank.material LeafBank.values LeafBank.stored

theorem cacheCap (hN : 2^32 ≤ N) (hn : n ≤ leafM N)
    (w p : Bool) (k : LeafKey) (hd : d < Nodal.orders) (j : ℕ) :
    ‖unpack (keepBits N) ((LeafBank.write N k w p d j).out.getD n 0)‖ ≤
      2*(leafM N:ℝ)^2*Fixed.ceiling N := by
  let v := unpack (keepBits N) ((LeafBank.write N k w p d j).out.getD n 0)
  let a := ∑ i ∈ Ioc 0 n, Nodal.leafCell N k w p d j i
  have hc : ‖a‖ ≤ n*(leafM N * Fixed.ceiling N) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun i hi => cellCap hN ((mem_Ioc.mp hi).2.trans hn) w p k hd j)).trans_eq ?_)
    rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  have hm : (1:ℝ) ≤ leafM N := by exact_mod_cast (show 1 ≤ leafM N from (Safe.balanced N).pos)
  have he : stepSize (leafBits N) ≤ leafM N*Fixed.ceiling N :=
    (stepSmall _).trans (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (by norm_num)))
  have ht := (norm_add_le (v-a) a).trans (add_le_add (LeafBank.writeError hN hn w p k hd j) hc)
  rw [sub_add_cancel] at ht
  have h1 : (n:ℝ) ≤ leafM N := by exact_mod_cast hn
  have hp : (0:ℝ) ≤ leafM N * Fixed.ceiling N := by unfold Fixed.ceiling; positivity
  exact ht.trans ((add_le_add (mul_le_mul h1 he (by unfold stepSize; positivity) (by positivity))
    (mul_le_mul_of_nonneg_right h1 hp)).trans_eq (by ring))


theorem cacheFits (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hl : l ≤ N.sqrt)
    (w p : Bool) (x : ℝ) (hd : d < orders) (hj : j < d+1) :
    let pair := fetchPair (Fixed.fetch N (LeafBank.material N w) (Nodal.leafKey N x l)) d j
    Fixed.fits (signedBits N) ((if p then pair.2 else pair.1).getD n 0) := by
  rw [LeafBank.fetchEq hN hl,LeafBank.pairEq _ _ _ hd hj]
  cases p <;> exact fitsOfCap (cacheCap hN hn w _ _ hd j)

end WidthProof

namespace TransferWidth
open Line Line.Fixed Level
theorem floorNear (N e : ℕ) : e-floorBlock (Level.width N 2) e ≤ leafM N := by
  have hp : 0 < leafM N := (Safe.balanced N).pos
  change e - ((e-1)/leafM N*leafM N) ≤ leafM N
  have := Nat.mod_add_div (e-1) (leafM N)
  rw [mul_comm (leafM N)] at this
  have := Nat.mod_lt (e-1) hp
  omega

end TransferWidth

namespace RegularCount
open Line Line.Fixed Level
open Nodal (orders)
variable {N e : ℕ}
attribute [local irreducible] LeafBank.material

theorem leafBuilt (hn : 2^32 ≤ N) (he : e ≤ N.sqrt) (s : ℕ) (w : Bool) :
    let l := floorBlock (Level.width N 2) e
    leafStored (signedBits N) orders (e-l) (Level.leaf N s l (LeafBank.material N w)).data := by
  intro l
  have hl : l ≤ N.sqrt := (Nat.div_mul_le_self (e-1) (Level.width N 2)).trans (by omega)
  rw [Level.leafEq]
  intro i hi j hj p
  exact WidthProof.cacheFits hn (TransferWidth.floorNear N e) hl w p (Line.angle N s)
    hi (Nat.lt_succ_of_le hj)

end RegularCount
end Rectangles.Analysis.Digits.Fast
