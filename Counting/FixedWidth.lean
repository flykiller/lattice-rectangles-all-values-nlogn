import FixedCount
noncomputable section
namespace Rectangles.Analysis.Line.Fixed
open Safe Far Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N n i d : ℕ}

theorem cellCap (hn : 2^32 ≤ N) (hi : i ≤ leafM N)
    (w p : Bool) (k : LeafKey) (hd : d < Nodal.orders) (j : ℕ) :
    ‖Nodal.leafCell N k w p d j i‖ ≤ leafM N * ceiling N := by
  rw [Nodal.leafCell]
  split
  · rw [norm_zero]; unfold ceiling; positivity
  · rename_i hf
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (attenuate hi _)).trans
      (mul_le_mul (multCap hi p) (harmonicCap hn k hf w hd) (norm_nonneg _) (by positivity))

theorem prefixCap (hN : 2^32 ≤ N) (hn : n ≤ leafM N)
    (w p : Bool) (k : LeafKey) (hd : d < Nodal.orders) (j : ℕ) :
    ‖unpack (keepBits N) ((write N k w p d j).out.getD n 0)‖ ≤
      2*(leafM N:ℝ)^2*ceiling N := by
  let v := unpack (keepBits N) ((write N k w p d j).out.getD n 0)
  let a := ∑ i ∈ Ioc 0 n, Nodal.leafCell N k w p d j i
  have hc : ‖a‖ ≤ n*(leafM N * ceiling N) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun i hi => cellCap hN ((mem_Ioc.mp hi).2.trans hn) w p k hd j)).trans_eq ?_)
    rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  have hm : (1:ℝ) ≤ leafM N := by exact_mod_cast (show 1 ≤ leafM N from (balanced N).pos)
  have he : stepSize (leafBits N) ≤ leafM N*ceiling N :=
    (stepSmall _).trans (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (by norm_num)))
  have ht := (norm_add_le (v-a) a).trans (add_le_add (writeError hN hn w p k hd j) hc)
  rw [sub_add_cancel] at ht
  have h1 : (n:ℝ) ≤ leafM N := by exact_mod_cast hn
  have hp : (0:ℝ) ≤ leafM N * ceiling N := by unfold ceiling; positivity
  exact ht.trans ((add_le_add (mul_le_mul h1 he (by unfold stepSize; positivity) (by positivity))
    (mul_le_mul_of_nonneg_right h1 hp)).trans_eq (by ring))

def magBits (N : ℕ) :=
  keepBits N + 1 + 2*Nat.clog 2 (leafM N) + guardBits N

-- One extra bit above the inclusive power bound and one for the sign.
def signedBits (N : ℕ) := magBits N + 2

theorem fitsOfCap {v : VecZ}
    (h : ‖unpack (keepBits N) v‖ ≤ 2*(leafM N:ℝ)^2*ceiling N) :
    fits (signedBits N) v := by
  have hk : (leafM N:ℝ) ≤ 2^Nat.clog 2 (leafM N) := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (leafM N))
  have hm : 2*(leafM N:ℝ)^2*ceiling N * 2^keepBits N ≤ 2^magBits N := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 2) (by norm_num))
      (by unfold ceiling; positivity)) (by positivity)).trans_eq ?_
    unfold magBits ceiling
    rw [pow_add,pow_add,pow_add,mul_comm 2 (Nat.clog 2 (leafM N)),pow_mul]
    ring
  have aux (a : ℤ) (ha : |(a:ℝ) / 2^keepBits N| ≤ ‖unpack (keepBits N) v‖) :
      |a| < (2:ℤ)^(signedBits N-1) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^keepBits N)] at ha
    have hu := ((div_le_iff₀ (by positivity : 0 < (2:ℝ)^keepBits N)).mp (ha.trans h)).trans hm
    have hb : (2:ℝ)^magBits N < 2^(signedBits N-1) :=
      pow_lt_pow_right₀ (by norm_num) (by unfold signedBits; omega)
    exact_mod_cast (hu.trans_lt hb)
  exact ⟨aux _ (Complex.abs_re_le_norm (unpack (keepBits N) v)),aux _ (Complex.abs_im_le_norm (unpack (keepBits N) v))⟩

theorem prefixFits (hN : 2^32 ≤ N) (hn : n ≤ leafM N)
    (w p : Bool) (k : LeafKey) (hd : d < Nodal.orders) (j : ℕ) :
    fits (signedBits N) ((write N k w p d j).out.getD n 0) :=
  fitsOfCap (prefixCap hN hn w p k hd j)

theorem signedLinear (hn : 2 ≤ N) :
    signedBits N ≤ 21*precision N + 3*(2*precision N/5) + 131 + matrixBits + Nat.clog 2 Nodal.orders := by
  have hh : Nat.clog 2 N.sqrt ≤ precision N :=
    Nat.clog_mono_right 2 (show N.sqrt ≤ N+2 by have := Nat.sqrt_le_self N; omega)
  have he : Nat.clog 2 (leafM N) = 2*Nat.clog 2 N.sqrt/5 := Nat.clog_pow _ _ (by decide)
  have hu := (precisions hn).1
  unfold signedBits magBits guardBits
  omega

end Rectangles.Analysis.Line.Fixed
