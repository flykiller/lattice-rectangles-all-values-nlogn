import FastBrushSpan

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Harmonic
open Line.ZTransform (load)
variable {I J : α → ℕ} {g m' r b : ℕ}

theorem cover (hg : 0 < g) (hm : 0 < m') (ht : g*m' ≤ N) :
    ∃ i < budget N, active N i ∧ left N i = g ∧ right N i = m' := by
  let k := Nat.log 2 g
  let b := 2^k
  let d := N/b
  have hn := lt_of_lt_of_le (Nat.mul_pos hg hm) ht
  have hu : g ≤ N := (Nat.le_mul_of_pos_right _ hm).trans ht
  have hb : 0 < b := pow_pos (by decide) _
  have hl : b ≤ g := Nat.pow_log_le_self _ hg.ne'
  have ha : g < 2*b := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) g
    rw [pow_succ'] at hh
    exact hh
  have hk : k < precision N+1 := by
    apply Nat.log_lt_of_lt_pow hg.ne'
    rw [pow_succ']
    have := precisionBound N
    omega
  have hd : m' ≤ d := by
    rw [show d=N/b from rfl,Nat.le_div_iff_mul_le hb,mul_comm]
    exact (Nat.mul_le_mul_right m' hl).trans ht
  have hp : 0 < d := lt_of_lt_of_le hm hd
  let z := d*(g-b)+(m'-1)
  have hz : z < N := by
    have he : z < ((g-b)+1)*d := by rw [Nat.add_mul,one_mul,mul_comm (g-b)];unfold z;omega
    exact lt_of_lt_of_le he ((Nat.mul_le_mul_right d (show g-b+1 ≤ b by omega)).trans
      (Nat.mul_div_le N b))
  let i := N*k+z
  have hdv : i/N = k := by rw [show i=N*k+z from rfl,Nat.mul_add_div hn,Nat.div_eq_of_lt hz,add_zero]
  have hr : i%N = z := by rw [show i=N*k+z from rfl,Nat.mul_add_mod,Nat.mod_eq_of_lt hz]
  have he : base N i = b := by rw [base,hdv]
  have hw : width N i = d := by rw [width,he]
  have h₁ : left N i = g := by
    rw [left,he,hr,hw,show z=d*(g-b)+(m'-1) from rfl,Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by omega : m'-1 < d),add_zero,Nat.add_sub_of_le hl]
  have h₂ : right N i = m' := by
    rw [right,hr,hw,show z=d*(g-b)+(m'-1) from rfl,Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : m'-1 < d)]
    omega
  refine ⟨i,(Nat.div_lt_iff_lt_mul hn).mp (by rwa [hdv] : i/N < precision N+1),?_,h₁,h₂⟩
  rw [active,dest,h₁,h₂,he]
  exact ⟨ha,ht⟩

end Harmonic
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
