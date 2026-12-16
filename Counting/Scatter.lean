import SpreadGrid
noncomputable section
namespace Rectangles.Analysis.Spread
open Finset Poles Geometry
open scoped Classical

/-- All primitive indices, once each, including denominator one. -/
abbrev Source := (d : ℕ) × U d
def sources (N : ℕ) : Finset Source := (Ico 1 (4*Nat.sqrt N)).sigma units
def coefficient (N : ℕ) (ord : Bool) (s : Source) :=
  jointWeight ord (Nat.sqrt N) (weights N) s.1 s.2
def mass (N : ℕ) (ord : Bool) := ∑ s ∈ sources N, ‖coefficient N ord s‖
def lag (N : ℕ) (s : Source) (k : ℤ) := weight (nodes (width N)) atNode (frac N s.2) k
def shifted (N : ℕ) (ord : Bool) (s : Source) :=
  coefficient N ord s * wave (primitivePhase s.2) (middle N)

def uniformArray (N : ℕ) (ord : Bool) (j : ℕ) :=
  ∑ s ∈ sources N, ∑ k ∈ nodes (width N),
    if indexAt N s.2 k = j then shifted N ord s * (lag N s k:ℂ) else 0

def dft (Q : ℕ) (Y : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ range Q, Y j * osc (angleAt Q i) j

def sampled (N : ℕ) (ord : Bool) (n : ℕ) :=
  dft (size N) (uniformArray N ord) (wrap (size N) (offset N n))

theorem oscAdd (a x y : ℝ) : osc a (x+y) = osc a x * osc a y := by
  rw [osc,osc,osc,Complex.ofReal_add,mul_add,Complex.exp_add]

/-- The signed frequency and source displacements wrap independently. -/
theorem oneSource (N : ℕ) (ord : Bool) (n : ℕ) (s : Source) :
    (∑ k ∈ nodes (width N), ∑ j ∈ range (size N),
      (if indexAt N s.2 k = j then shifted N ord s * (lag N s k:ℂ) else 0) *
        osc (angleAt (size N) (wrap (size N) (offset N n))) j) =
    coefficient N ord s * approxPhase N n s.2 := by
  simp only [approxPhase,stencil,interpolant,mul_sum]
  apply sum_congr rfl
  intro k _
  have hm := wrapMem (sizePos N) (baseIndex N s.2+k)
  rw [sum_eq_single_of_mem _ hm]
  · simp only [indexAt, ite_true, bothWrap (sizePos N), Int.cast_add, oscAdd, shifted, lag, atNode]
    ring
  · intro j _ hj
    rw [indexAt, ite_eq_right (Ne.symm hj), zero_mul]

theorem scatterIdentity (N : ℕ) (ord : Bool) (n : ℕ) :
    sampled N ord n = ∑ s ∈ sources N, coefficient N ord s * approxPhase N n s.2 := by
  simp only [sampled,dft,uniformArray,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  exact oneSource N ord n s

theorem orderError {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hu : n ≤ N) (ord : Bool) :
    ‖sampled N ord n - jointOrder ord (Nat.sqrt N) (weights N) n‖ ≤
      mass N ord * phaseBound N := by
  have he : jointOrder ord (Nat.sqrt N) (weights N) n =
      ∑ s ∈ sources N, coefficient N ord s * wave (primitivePhase s.2) n := by
    rw [sources,sum_sigma,jointOrder]
    simp only [coefficient,mul_comm]
  rw [scatterIdentity,he,← sum_sub_distrib,mass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro s hs
  rw [← mul_sub,norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (approxPhaseError hN hn hu
    (mem_Ico.mp (mem_sigma.mp hs).1).1 _) (norm_nonneg _)

def spreadMain (N n : ℕ) :=
  if n = 0 then 0 else
    sampled N false n + n*sampled N true n + third (Nat.sqrt N) (weights N) true n * Complex.I

def spreadError (N : ℕ) := (mass N false + N * mass N true) * phaseBound N

theorem spreadBound {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hu : n ≤ N) :
    ‖spreadMain N n - jointMain N n‖ ≤ spreadError N := by
  simp only [spreadMain,jointMain,ite_eq_right hn.ne',add_sub_add_right_eq_sub,
    add_sub_add_comm,← mul_sub]
  rw [spreadError,add_mul,mul_assoc]
  apply norm_add_le_of_le (orderError hN hn hu false)
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_mul (Nat.cast_le.mpr hu) (orderError hN hn hu true) (norm_nonneg _)
    (Nat.cast_nonneg _)

theorem spreadCounts {N n : ℕ} (hN : provenCut ≤ N) (he : spreadError N ≤ 1/16)
    (hn : n ≤ N) : countFrom N (roundedResult N (spreadMain N)) n = ((rectangles n).card : ℤ) := by
  have hh := cutoffBase.trans hN
  exact approximateCounts hN _ (fun _ hk hkN => (spreadBound (by omega) hk hkN).trans he) hn

theorem sourcesBound (N : ℕ) : (sources N).card ≤ 16*N := by
  rw [sources,card_sigma,← rootMass]
  exact (rootBound (Nat.sqrt N)).trans
    (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.sqrt_le N))

/-- The number of root-node contributions to both uniform arrays. -/
theorem scatterCost {N : ℕ} (hN : 2 ≤ N) :
    2*(sources N).card*(nodes (width N)).card ≤ 64*N*precision N := by
  rw [nodeCount]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (sourcesBound N))
    (Nat.mul_le_mul_left 2 (widthBounds hN).2)).trans_eq (by ring)

#print axioms scatterIdentity
#print axioms spreadCounts
#print axioms scatterCost
end Rectangles.Analysis.Spread
