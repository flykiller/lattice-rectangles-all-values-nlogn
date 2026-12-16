import FastCyclicMachine
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

open Rectangles.Paper (Word State Runs Fits)
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

theorem compareFits (n N : ℕ) : Fits compareProgram N (widthAt n N) N := by
  have hw := capacity n N
  have hp : precision N ≤ widthAt n N := by
    unfold widthAt wordFactor
    exact Nat.le_mul_of_pos_left _ (by omega)
  have he : N < 2^widthAt n N := by
    have hh : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
    exact lt_of_lt_of_le (by omega : N < 2^precision N) (Nat.pow_le_pow_right (by decide) hp)
  refine ⟨le_rfl,he,he.le,?_,?_⟩
  · exact le_trans (by decide : compareProgram.length ≤ 2^4)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · intro x k h
    simp [compareProgram] at h ⊢
    omega

-- This is the decision stage only. The arithmetic producing x and y is
-- outside this run. No bound on a complete table build is inferred here.
theorem cutoffRuns (ha : a ≤ precision N) (hi : i ≤ 514*Short.radius N)
    (hj : j ≤ 514*Short.radius N) (hk : k ≤ N.sqrt) (t : Fin orders)
    (mem : ℕ → Word (widthAt orders N)) :
    let w := widthAt orders N
    let x := coord orders N a i j k t.val
    let u := sub (mul (num 16) (mag x)) (num (denom N ^ 2))
    let st := loadArgs w (u.eval 3).1 (u.eval (depth orders u+2)).1 mem
    Fits compareProgram N w N ∧
    ∃ (s : State w) (steps cost : ℕ), Runs compareProgram N st s steps cost ∧
      steps ≤ 8 ∧ cost ≤ 48*w ∧ s.mem = mem ∧
      ((s.reg 5).val = 1 ↔ 1/4 ≤ ‖Words.coords N a i j t + k‖) := by
  have hx := (entryFits (coordCap Fixed.sizePos ha hi hj hk t.val)).cutoff
  obtain ⟨s,r,c,hr,hk',hc,hm,hv⟩ := signRuns hx mem N
  refine ⟨compareFits _ _,s,r,c,hr,hk',hc,hm,?_⟩
  rw [hv,← keepEq Fixed.sizePos (denomPos N) (coordEq N a i j k t)]
  change (keep orders (denom N) (coord orders N a i j k t.val)).toNat = 1 ↔ _
  cases keep orders (denom N) (coord orders N a i j k t.val) <;> decide

