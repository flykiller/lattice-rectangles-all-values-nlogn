import FastTapeCutoff
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ circuit threshold
def factorFor (n c e : ℕ) := (80*515^2*n*(10*e)^e)*(c*Width.wordFactor n^e)

theorem amortize {e c : ℕ} (hN : 2^32 ≤ N) (hn : n = orders) :
    touches n N hn * (c*Width.widthAt n N^e) ≤ factorFor n c e*N := by
  calc
    _ = touches n N hn * (precision N)^e * (c*Width.wordFactor n^e) := by
      rw [Width.widthAt,mul_pow]; ring
    _ ≤ touches n N hn * (precision N+1)^e * (c*Width.wordFactor n^e) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
    _ ≤ _ := (Nat.mul_le_mul_right _ (totalBound n N e hn hN)).trans_eq (by
      unfold factorFor; ring)

-- One cutoff per component in both columns and both powers. This covers
-- the calls themselves. No load-time construction of descriptors is assumed free.
theorem cutoffBudget (hN : 2^32 ≤ N) :
    let w := Width.widthAt orders N
    ∃ K B : ℕ,
      touches orders N rfl * K ≤ factorFor orders 29195 2 * N ∧
      touches orders N rfl * B ≤ factorFor orders 175170 3 * N ∧
      ∀ a i j k, a ≤ precision N → i ≤ 514*Short.radius N → j ≤ 514*Short.radius N →
        k ≤ N.sqrt → ∀ (t : Fin orders) (s : Bank w) (M : Mem w),
        let mem := place M (tape orders N a i j k t.val)
        Fits cutoff N w N ∧ ∃ (r : State w) (steps cost : ℕ),
          Runs cutoff N (⟨0,s,mem⟩ : State w) r steps cost ∧ steps ≤ K ∧ cost ≤ B ∧
          Keeps mem r.mem 32 ∧ ((r.reg 5).val = 1 ↔ 1/4 ≤ ‖Words.coords N a i j t + k‖) := by
  let w := Width.widthAt orders N
  refine ⟨29195*w^2,175170*w^3,amortize hN rfl,amortize hN rfl,?_⟩
  intro a i j k ha hi hj hk t s M
  exact (cutoffRuns hN ha hi hj hk t s M).2

