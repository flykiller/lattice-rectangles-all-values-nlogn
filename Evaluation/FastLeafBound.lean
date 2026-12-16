import FastLeafValues
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

open _root_.Rectangles.Analysis.Tree Finset
noncomputable section
attribute [local irreducible] material values column

theorem termError (hN : 2^32 ≤ N) {i d : ℕ} (hi : i ≤ leafM N)
    (w p : Bool) (k : LeafKey) (hd : d < Nodal.orders) (j : ℕ) :
    ‖unpack (keepBits N) (encode (keepBits N) (cell N k w p d j i)) -
      Nodal.leafCell N k w p d j i‖ ≤ stepSize (leafBits N) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cell N k w p d j i) _).trans
    ((add_le_add (encodeBound _ _) (cellError hN hi k w p hd j)).trans_eq ?_)
  rw [keepBits,stepSize,stepSize,pow_succ,mul_inv]
  ring

theorem writeError (hN : 2^32 ≤ N) (hn : n ≤ leafM N)
    (w p : Bool) (k : LeafKey) {d : ℕ} (hd : d < Nodal.orders) (j : ℕ) :
    ‖unpack (keepBits N) ((write N k w p d j).out.getD n 0) -
      ∑ i ∈ Ioc 0 n, Nodal.leafCell N k w p d j i‖ ≤ n * stepSize (leafBits N) := by
  rw [write,accExact _ _ hn,unpackSum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun i hi => termError hN ((mem_Ioc.mp hi).2.trans hn) w p k hd j)).trans_eq ?_)
  rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]

theorem pairError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hl : l ≤ N.sqrt)
    (w p : Bool) (k : LeafKey) {d j : ℕ} (hd : d < Nodal.orders) (hj : j < d+1) :
    ‖loadPair N n p l (fetchPair (stored N w k) d j) - reference N n w p l k d j‖ ≤
      2*leafM N*stepSize (leafBits N) := by
  have aux (q : Bool) (c : ℂ) (hc : ‖c‖ ≤ 1) :
      ‖c*unpack (keepBits N) ((write N k w q d j).out.getD n 0) -
        c*(Nodal.leafColumn N k w q d j).getD n 0‖ ≤ leafM N*stepSize (leafBits N) := by
    rw [← mul_sub,norm_mul,Nodal.leafColumnEq hn]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      ((writeError hN hn w q k hd j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
        (by unfold stepSize; positivity)))
  rw [pairEq _ _ _ hd hj,loadPair,reference,add_sub_add_comm]
  exact (norm_add_le_of_le (aux false _ (wtBound N p hl)) (aux true _ (weightBound (by omega) p))).trans_eq
    (by ring)

set_option maxHeartbeats 600000 in
theorem farError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hl : l ≤ N.sqrt) (s : ℝ) (w p : Bool) :
    ‖farValue N s l n p (stored N w (Nodal.leafKey N s l)) -
      Nodal.leafSum N s l n w p‖ ≤ stepSize (nodeBits N+2) := by
  let k := Nodal.leafKey N s l
  let x := displace N (Nodal.leafA N s l)
  let y := displace N (Nodal.leafB N s)
  let E := 2*leafM N*stepSize (leafBits N)
  have he : 0 ≤ E := by unfold E stepSize; positivity
  have aux (d : ℕ) (hd : d ∈ range Nodal.orders) :
      ‖∑ j ∈ range (d+1), (blend x y d j *
       (loadPair N n p l (fetchPair (stored N w k) d j) - reference N n w p l k d j))‖ ≤ E := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b:=∑ j ∈ range (d+1), ‖blend x y d j‖ * E) ?_ ?_
    · apply sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (pairError hN hn hl w p k (mem_range.mp hd)
        (mem_range.mp hj)) (norm_nonneg _)
    · rw [← sum_mul]
      exact mul_le_of_le_one_left he (Fixed.mass _ _ (dispBound _ _) (dispBound _ _) _)
  have hh := (norm_sum_le _ _).trans (sum_le_sum aux)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  simp only [mul_sub,sum_sub_distrib] at hh
  exact hh.trans (Fixed.budget N)

attribute [local irreducible] stored
theorem leafError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hr : l+n ≤ N.sqrt)
    (s : ℝ) (w p : Bool) :
    ‖Fixed.lookup N s l n w p (material N w) - segment (Nodal.targetRow N s w p) l (l+n)‖ ≤
      stepSize (nodeBits N+2) + Nodal.tolerance N s := by
  have hl : l ≤ N.sqrt := by omega
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Nodal.leafRead N s l n w p) _).trans
    (add_le_add ?_ (Nodal.leafReadError hN hn hr s w p))
  have ht (k : LeafKey) : (stored N w k).tips = tipsTable N k := by
    rw [stored,leaf]
    dsimp only
    rw [Short.tipsEq _ _ w,integerLeaf]
    exact (Build.fillSpec _ _ _).1
  simp only [Fixed.lookup,LeafBank.fetchEq hN hl,ht,Nodal.leafRead]
  change ‖Nodal.leafNear N s l n w p + farValue N s l n p (stored N w (Nodal.leafKey N s l)) -
    (Nodal.leafNear N s l n w p + Nodal.leafSum N s l n w p)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  exact LeafBank.farError (by omega) hn hl s w p

theorem readZError (hN : 2^32 ≤ N) (hn : n ≤ Short.width N) (hl : l ≤ N.sqrt)
    (x : ℤ) (hm : 0 < m) (w p : Bool) (hd : d < Nodal.orders) (hj : j < d+1) :
    ‖Short.decode N l p (Short.readZ N (material N w) x m l n d j) -
       reference N n w p l (Nodal.leafKey N ((x:ℝ)/m) l) d j‖ ≤
      2*leafM N*stepSize (leafBits N) := by
  have he : Short.fetchZ N (material N w) x m l =
      Fixed.fetch N (material N w) (Short.key N x m l) := rfl
  rw [Short.readZ,he,Short.keyEq N x hm,LeafBank.fetchEq hN hl]
  exact pairError hN hn hl w p _ hd hj

