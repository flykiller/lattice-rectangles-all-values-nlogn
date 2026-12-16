import FastOperandTable
namespace Rectangles.Analysis.Digits.Fast.WidthProof
open Line Line.Fixed Safe Far Transfer Finset _root_.Rectangles.Analysis.Tree
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k j : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

open Real
attribute [local irreducible] NodeEval.nodes
theorem kernelCap (hn : 2 ≤ N) (hb : 0 < b) (x : ℝ) (w : Bool) :
    ‖Line.kernel w (Line.rawPhase N x b)‖ ≤ (2*(N:ℝ))^2 := by
  let z := Complex.exp (Line.rawPhase N x b)
  have he : ‖z‖ = boosted N ^ b := by
    have hr : boosted N = exp (-Safe.depth N) := by
      unfold boosted radius Safe.depth
      push_cast
      congr 1
      ring
    rw [hr,← Real.exp_nat_mul,Complex.norm_exp]
    simp [Line.rawPhase]
  obtain ⟨hl,hu⟩ := pointNorm hn 0
  have hp := pow_lt_one₀ (hl ▸ norm_nonneg _ : 0 ≤ boosted N) hu hb.ne'
  have hv := he.trans_lt hp
  have hs : 1-boosted N^b ≤ ‖1-z‖ := by
    simpa only [norm_one,he] using norm_sub_norm_le (1:ℂ) z
  have ht := (inv_anti₀ (sub_pos.mpr hp) hs).trans (capSize hn hb).2
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  cases w
  · change ‖geom z‖ ≤ _
    rw [geom,norm_div,div_eq_mul_inv]
    exact (mul_le_of_le_one_left (by positivity) hv.le).trans (ht.trans (by nlinarith))
  · change ‖moment z‖ ≤ _
    rw [moment,norm_div,norm_pow,div_eq_mul_inv,← inv_pow]
    exact (mul_le_of_le_one_left (by positivity) hv.le).trans
      (pow_le_pow_left₀ (by positivity) ht 2)

theorem jobCap {q : Line.Job} (hn : 2 ≤ N) (hm : 0 < m) (hv : Nodal.valid N m q)
    (t : ℕ) (w p : Bool) (j : Fin 94) :
    ‖runJob N t m w p q j‖ ≤ (2:ℝ)^(2+3*precision N) := by
  have hsub : indicesOf N t q ⊆ Ioc 0 N.sqrt := by
    cases q with
    | whole l r => exact Ioc_subset_Ioc (Nat.zero_le _) hv.2.1
    | focused k l r => exact clusterWithin.trans (Ioc_subset_Ioc (Nat.zero_le _) hv.2.2.2.2.1)
  have hc : ((indicesOf N t q).card:ℝ) ≤ 2^precision N := by
    have hh := card_le_card hsub
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact_mod_cast hh.trans ((Nat.sqrt_le_self N).trans (precisionBound N))
  rw [jobAngleEq (by exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sqrt_pos.mpr (show 0 < N by omega))) hm : 0 < Line.bins N m),atAngle]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g:=fun _ => (2*(N:ℝ))^2) ?_).trans ?_)
  · intro b hb
    have hh := mem_Ioc.mp (hsub hb)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (wtBound N p hh.2)).trans (kernelCap hn hh.1 _ _)
  · rw [sum_const,nsmul_eq_mul]
    have hN : (N:ℝ) ≤ 2^precision N := by exact_mod_cast precisionBound N
    refine (mul_le_mul hc (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN
      (by norm_num : (0:ℝ) ≤ 2)) 2) (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add,mul_comm 3 (precision N),pow_mul]; ring

def nodeWidth (N : ℕ) := Direct.bits N+3*precision N+5
theorem nodeStored {q : Line.Job} (hn : 2^32 ≤ N) (hm : 0 < m) (hv : Nodal.valid N m q)
    (t : ℕ) (w p : Bool) (j : Fin 94) :
    Fixed.fits (nodeWidth N) (NodeEval.nodes N t m w p q j) := by
  have hh := triangle (NodeEval.nodesValid hn t m w p q hm hv j)
    (jobCap (by omega) hm hv t w p j)
  apply ZTransform.signedCap (B:=Direct.bits N) (c:=2+3*precision N+1) _ (by unfold nodeWidth; omega)
  have he : stepSize (nodeBits N) ≤ (2:ℝ)^(2+3*precision N) :=
    (stepSmall _).trans (one_le_pow₀ (by norm_num))
  rw [pow_succ]
  exact hh.trans ((add_le_add he le_rfl).trans_eq (by ring))

