import Rows
import Result

noncomputable section
namespace Rectangles.Analysis
open Finset Window

theorem tailDerivative {u : ℂ} (hu : ‖u‖ < 1) (T : ℕ) :
    HasDerivAt (tail T) (deriv (tail T) u) u ∧
    u * deriv (tail T) u = dotTail T u := by
  have hn := oneSub hu
  have h := (hasDerivAt_pow T u).mul ((hasDerivAt_id' u).fun_div
    ((hasDerivAt_id' u).const_sub 1) hn)
  change HasDerivAt (tail T) _ _ at h
  rw [h.deriv]
  refine ⟨h,?_⟩
  unfold dotTail geom moment
  cases T with
  | zero => simp; ring
  | succ T =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

theorem averageTail (N : ℕ) (hN : 0 < N) (u : ℂ) :
    D (order N) (angle N) u =
      ∑ h ∈ range (Nat.sqrt N), (weights N h : ℂ) * tail (Nat.sqrt N+h) u := by
  unfold D W
  rw [orderEq N hN,mul_sum,sum_mul]
  apply sum_congr rfl
  intro h _
  unfold weights tail geom
  rw [pow_add]
  ring

theorem averageDot (N : ℕ) (hN : 0 < N) {u : ℂ} (hu : ‖u‖ < 1) :
    u * deriv (D (order N) (angle N)) u =
      ∑ h ∈ range (Nat.sqrt N), (weights N h : ℂ) * dotTail (Nat.sqrt N+h) u := by
  have ht := HasDerivAt.fun_sum (u := range (Nat.sqrt N)) (fun h _ =>
    (tailDerivative hu (Nat.sqrt N+h)).1.const_mul (weights N h : ℂ))
  rw [← show D (order N) (angle N) =
      fun z => ∑ h ∈ range (Nat.sqrt N), (weights N h : ℂ) * tail (Nat.sqrt N+h) z
      from funext (averageTail N hN)] at ht
  rw [ht.deriv,mul_sum]
  apply sum_congr rfl
  intro h _
  rw [mul_left_comm,(tailDerivative hu (Nat.sqrt N+h)).2]

/-- Equations (4) and (5), using the same D as in the off-arc bound. -/
def contribution (N : ℕ) (w : Bool) (z : ℂ) (p : Pair) : ℂ :=
  let a := z^p.1
  let b := z^p.2
  let c := z^(p.1+p.2)
  let d := D (order N) (angle N)
  if w then ((p.1-p.2 : ℕ) : ℂ) *
    (geom b * (a * deriv d a) - moment b*(d a - d c))
  else geom b * d a - (1+geom b)*d c

def correction (N : ℕ) (w : Bool) (z : ℂ) :=
  ∑ p ∈ (pairs (Nat.sqrt N)).toFinset, contribution N w z p

theorem layerAverage (N : ℕ) (hN : 0 < N) (w : Bool) {z : ℂ} (hz : ‖z‖ < 1)
    (p : Pair) (hp : p ∈ (pairs (Nat.sqrt N)).toFinset) :
    (∑ h ∈ range (Nat.sqrt N), (weights N h : ℂ) * layer w z p (Nat.sqrt N+h)) =
      contribution N w z p := by
  simp only [List.mem_toFinset,memPairs] at hp
  have ha := smallPower hz (show 0 < p.1 by omega)
  cases w
  · simp only [layer,contribution,Bool.false_eq_true,ite_false,averageTail N hN,
      mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro h _
    ring
  · simp only [layer,contribution,ite_true,averageDot N hN ha,averageTail N hN,
      mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro h _
    ring

theorem correctionSeries (N : ℕ) (hN : 0 < N) (w : Bool) {z : ℂ}
    (hz : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    (∑' k, correctionCoeff (Nat.sqrt N) (weights N) w k * z^k) =
      correction N w z := by
  let K := Nat.sqrt N
  have hs (h : ℕ) (_ : h ∈ range K) :
      Summable (fun k => (weights N h : ℂ) * ((piece K (K+h) w k : ℂ)*z^k)) := by
    apply Summable.mul_left
    apply Summable.of_norm
    simpa only [norm_mul,norm_pow] using
      absolute (by norm_num : (0 : ℝ) ≤ 8) (pieceGrowth K (K+h) w) hz hz1
  calc
    _ = ∑' k, ∑ h ∈ range K, (weights N h : ℂ) * ((piece K (K+h) w k : ℂ)*z^k) := by
      have he (h : ℕ) : cutoff K h = cutoff 0 (K+h) := by funext i; simp [cutoff]
      change (∑' k, correctionCoeff K (weights N) w k * z^k) = _
      simp only [correctionCoeff,piece,sum_mul,mul_assoc,he]
    _ = ∑ h ∈ range K, (weights N h : ℂ) * ∑' k, (piece K (K+h) w k : ℂ)*z^k := by
      rw [Summable.tsum_finsetSum hs]
      simp only [tsum_mul_left]
    _ = _ := by
      simp_rw [pieceClosed K _ w hz hz1,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (layerAverage N hN w hz1)

#print axioms correctionSeries
end Rectangles.Analysis
