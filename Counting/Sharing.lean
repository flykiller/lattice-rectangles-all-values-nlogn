import Grouped
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset
open scoped Classical ComplexConjugate

theorem kernelReal {e : ℕ} (he : 1 < e) (u : U e) :
    (geom (primitivePhase u)).re = -1/2 := by
  let z := primitivePhase u
  have hp : 0 < e := by omega
  have hr := primitivePhaseOrder hp u
  have h : 1 - z ≠ 0 := by
    intro hh
    have hv := (hr.pow_eq_one_iff_dvd 1).mp (by rw [pow_one]; exact (sub_eq_zero.mp hh).symm)
    exact (Nat.not_le.mpr he) (Nat.le_of_dvd Nat.one_pos hv)
  have hz : ‖z‖ = 1 := hr.norm'_eq_one hp.ne'
  have hn : Complex.normSq (1-z) = 2*(1-z.re) := by
    rw [Complex.normSq_sub,Complex.normSq_eq_norm_sq z,hz]
    simp
    ring
  have hi : geom z = (1-z)⁻¹-1 := by rw [geom]; field_simp; ring
  change (geom z).re = _
  rw [hi,Complex.sub_re,Complex.inv_re,Complex.sub_re,Complex.one_re]
  have h0 := (Complex.normSq_pos.mpr h).ne'
  field_simp
  linear_combination -hn

def halfSum (d e : ℕ) (W : ℕ → ℂ) : ℝ :=
  (∑ h ∈ units e, (W (liftIndex d h⁻¹)).re)/2

theorem blockReal {d e : ℕ} (he : 1 < e) (X : ℕ → ℂ) (hx : ∀ k, (X k).im = 0)
    (u : U d) : (block d e X geom u).re = -halfSum d e X := by
  simp only [block,convolve,Complex.re_sum,Complex.mul_re,kernelReal he,hx,zero_mul,sub_zero,
    ← sum_mul,halfSum]
  ring

def shared (d e : ℕ) (X Y : ℕ → ℂ) (u : U d) :=
  block d e (fun k => pack (X k) (Y k)) geom u

theorem sharedLinear {d e : ℕ} (X Y : ℕ → ℂ) (u : U d) :
    shared d e X Y u = pack (block d e X geom u) (block d e Y geom u) := by
  simp only [shared,block,convolve,pack,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  ring

def unpackX (a b : ℝ) (z : ℂ) : ℂ := ↑(-a) + ↑(z.im+b)*Complex.I
def unpackIY (a b : ℝ) (z : ℂ) : ℂ := ↑(z.re+a) - ↑b*Complex.I

theorem splitBlock {d e : ℕ} (he : 1 < e) (X Y : ℕ → ℂ)
    (hx : ∀ k, (X k).im = 0) (hy : ∀ k, (Y k).im = 0) (u : U d) :
    unpackX (halfSum d e X) (halfSum d e Y) (shared d e X Y u) = block d e X geom u ∧
    unpackIY (halfSum d e X) (halfSum d e Y) (shared d e X Y u) =
      block d e Y geom u * Complex.I := by
  rw [sharedLinear]
  constructor <;> apply Complex.ext <;>
    simp [unpackX,unpackIY,pack,blockReal he X hx,blockReal he Y hy]

theorem bucketReal (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (d k : ℕ) :
    (bucket ord K μ w d k).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [bucket,map_sum]
  apply sum_congr rfl
  intro p _
  simp [scalar,factor,multiplier,apply_ite (starRingEnd ℂ)]

/-- One convolution with A supplies the unweighted first order and i times
    the weighted second order. One convolution with B gives the remaining term. -/
def jointBlock (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (d e : ℕ) (u : U d) :=
  let X := bucket false K μ false d
  let Y := bucket true K μ true d
  let Z := shared d e X Y u
  let a := halfSum d e X
  let b := halfSum d e Y
  if ord then unpackIY a b Z
  else pack (unpackX a b Z) (block d e (bucket false K μ true d) moment u)

theorem jointBlockEq (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) {d e : ℕ} (he : 1 < e) (u : U d) :
    jointBlock ord K μ d e u =
      pack (block d e (bucket ord K μ false d) (partner ord false) u)
           (block d e (bucket ord K μ true d) (partner ord true) u) := by
  obtain ⟨hx,hy⟩ := splitBlock he _ _ (bucketReal false K μ false d)
    (bucketReal true K μ true d) u
  have hz : block d e (bucket true K μ false d) (partner true false) u = 0 := by
    simp [block,convolve,bucket,multiplier]
  cases ord
  · exact congrArg (fun z => pack z (block d e (bucket false K μ true d) moment u)) hx
  · rw [hz,pack,zero_add]
    exact hy

def jointWeight (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (d : ℕ) (u : U d) :=
  pack (fixedSum ord K μ false d) (fixedSum ord K μ true d) +
    ∑ e ∈ divisors d, jointBlock ord K μ d e u

theorem jointWeightEq (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (d : ℕ) (u : U d) :
    jointWeight ord K μ d u =
      pack (convolutionValue ord K μ false d u) (convolutionValue ord K μ true d u) := by
  rw [jointWeight,sum_congr (rfl : divisors d = divisors d) (fun e he =>
    jointBlockEq ord K μ (mem_filter.mp he).2 u)]
  simp only [pack,convolutionValue,sum_add_distrib,← sum_mul]
  ring

def jointOrder (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ Ico 1 (4*K), ∑ u ∈ units d, wave (primitivePhase u) n * jointWeight ord K μ d u

theorem jointOrderEq (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (n : ℕ) :
    jointOrder ord K μ n = pack (exactOrder ord K μ false n) (exactOrder ord K μ true n) := by
  simp only [jointOrder,jointWeightEq,exactOrder,pack,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro u _
  ring

def jointMain (N n : ℕ) :=
  let K := Nat.sqrt N
  let μ := weights N
  if n = 0 then 0 else
    jointOrder false K μ n + n*jointOrder true K μ n + third K μ true n * Complex.I

theorem jointMainEq (N : ℕ) : jointMain N = mainPoles N := by
  funext n
  have hz : third (Nat.sqrt N) (weights N) false n = 0 := by simp [third,grouped,thirdWeight]
  by_cases hn : n = 0
  · simp [hn,jointMain,mainPoles,pack,groupedCoeff]
  simp only [jointMain,ite_eq_right hn,mainPoles,groupedCoeff,jointOrderEq,hz,pack]
  ring

#print axioms jointMainEq
end Rectangles.Analysis.Poles
