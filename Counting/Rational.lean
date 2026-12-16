import Rows
noncomputable section
namespace Rectangles.Analysis
open Finset Counts

/-- Setting the lower cutoff on x to zero leaves the entire layer. -/
theorem firstPiece (K h : ℕ) (w : Bool) (k : ℕ) :
    exactS (cutoff K h) w k = piece (K+h) 0 w k := by
  rw [piece,tailEq,exactS,bothSum,bothSum]
  apply sum_congr rfl
  intro t ht
  simp only [mem_product,List.mem_toFinset,memPairs] at ht
  have hn : ¬ t.2.1 ≤ 0 := by omega
  by_cases hp : t.1.1 ≤ K+h <;> simp [mainPart,cutoff,tailPart,hp,hn]

def rationalLayer (w : Bool) (z : ℂ) (p : Pair) : ℂ :=
  let a := z^p.1
  let c := z^(p.1+p.2)
  if w then ((p.1-p.2 : ℕ) : ℂ)*moment a * geom c else geom a * geom c

theorem layerZero (w : Bool) {z : ℂ} (hz : ‖z‖ < 1) (p : Pair)
    (ha : 0 < p.1) (hb : 0 < p.2) : layer w z p 0 = rationalLayer w z p := by
  have h1 := oneSub (smallPower hz ha)
  have h2 := oneSub (smallPower hz hb)
  have h3 := oneSub (smallPower hz (Nat.add_pos_left ha p.2))
  rw [pow_add] at h3
  have h4 : 1 - z^p.2 * z^p.1 ≠ 0 := by rwa [mul_comm]
  cases w <;> simp only [layer,rationalLayer,Bool.false_eq_true,ite_false,ite_true,
    dotTail,tail,geom,moment,pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_add,pow_add] <;>
    field_simp <;> ring

def phi (K : ℕ) (μ : ℕ → ℝ) (a : ℕ) :=
  ∑ h ∈ range K, if a ≤ K+h then μ h else 0

/-- Equation (3). The upper endpoint 2K−1 is inclusive. -/
def rational (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (z : ℂ) :=
  ∑ p ∈ (pairs (2*K-1)).toFinset, (phi K μ p.1 : ℂ)*rationalLayer w z p

theorem collectFirst (K : ℕ) (μ : ℕ → ℝ) (w : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑ h ∈ range K, (μ h : ℂ) * ∑ p ∈ (pairs (K+h)).toFinset, layer w z p 0)
      = rational K μ w z := by
  have he (h : ℕ) (hh : h ∈ range K) :
      (μ h : ℂ) * ∑ p ∈ (pairs (K+h)).toFinset, layer w z p 0 =
      ∑ p ∈ (pairs (2*K-1)).toFinset,
        ((if p.1 ≤ K+h then μ h else 0 : ℝ) : ℂ)*rationalLayer w z p := by
    have hs : (pairs (K+h)).toFinset =
        (pairs (2*K-1)).toFinset.filter (fun p => p.1 ≤ K+h) := by
      ext p
      simp only [List.mem_toFinset,mem_filter,memPairs]
      rw [mem_range] at hh
      omega
    rw [hs,sum_filter,mul_sum]
    apply sum_congr rfl
    intro p hp
    simp only [List.mem_toFinset,memPairs] at hp
    rw [layerZero w hz p (by omega) hp.1]
    split <;> simp
  rw [sum_congr rfl he,sum_comm]
  simp only [rational,phi,Complex.ofReal_sum,sum_mul]

theorem rationalSeries (K : ℕ) (μ : ℕ → ℝ) (w : Bool) {z : ℂ}
    (hz : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    (∑' k, rationalCoeff K μ w k*z^k) = rational K μ w z := by
  have hs (h : ℕ) (_ : h ∈ range K) :
      Summable (fun k => (μ h : ℂ) * ((piece (K+h) 0 w k : ℂ)*z^k)) := by
    apply Summable.mul_left
    apply Summable.of_norm
    simpa only [norm_mul,norm_pow] using
      absolute (by norm_num : (0 : ℝ) ≤ 8) (pieceGrowth (K+h) 0 w) hz hz1
  simp only [rationalCoeff,firstPiece,sum_mul,mul_assoc]
  rw [Summable.tsum_finsetSum hs]
  simp_rw [tsum_mul_left,pieceClosed _ 0 w hz hz1]
  exact collectFirst K μ w hz1

#print axioms rationalSeries
end Rectangles.Analysis
