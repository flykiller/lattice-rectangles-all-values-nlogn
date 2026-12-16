import Buckets
import Geometry
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset Geometry
open scoped Classical

theorem primitiveIndex {K : ℕ} (f : ℂ → ℂ) :
    (∑ r ∈ frequencies K, f r) =
      ∑ d ∈ Ico 1 (4*K), ∑ u ∈ units d, f (primitivePhase u) := by
  have he (r : ℂ) (hr : r ∈ frequencies K) : orderOf r ∈ Ico 1 (4*K) := by
    obtain ⟨d,hd,h⟩ := mem_biUnion.mp hr
    obtain ⟨hl,hu⟩ := mem_Ico.mp hd
    have hh := (rootMem hl r).mp h
    have hp := (isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hl,hh⟩).orderOf_pos
    exact mem_Ico.mpr ⟨hp,lt_of_le_of_lt (Nat.le_of_dvd hl
      (orderOf_dvd_iff_pow_eq_one.mpr hh)) hu⟩
  rw [← sum_fiberwise_of_maps_to he]
  apply sum_congr rfl
  intro d hd
  have hp : 0 < d := (mem_Ico.mp hd).1
  let : NeZero d := ⟨hp.ne'⟩
  symm
  refine sum_bij (fun u _ => primitivePhase u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    have h := primitivePhaseOrder hp u
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨d,hd,(rootMem hp _).mpr h.pow_eq_one⟩,h.eq_orderOf.symm⟩
  · intro u _ v _ h
    exact valInj hp ((primitiveRoot hp).pow_inj (valBound hp u) (valBound hp v) h)
  · intro r hr
    have ho := (mem_filter.mp hr).2
    have h : IsPrimitiveRoot r d := by rw [← ho]; exact IsPrimitiveRoot.orderOf r
    obtain ⟨i,hi,heq⟩ := (primitiveRoot hp).eq_pow_of_pow_eq_one h.pow_eq_one
    have hc := ((primitiveRoot hp).pow_iff_coprime hp i).mp (by rwa [heq])
    exact ⟨ZMod.unitOfCoprime i hc,memUnits hp _,by simp only [primitivePhase,valUnit hc hi,heq]⟩

def exactOrder (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :=
  ∑ d ∈ Ico 1 (4*K), ∑ u ∈ units d,
    wave (primitivePhase u) n * convolutionValue ord K μ w d u

theorem orderEqFourier (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :
    exactOrder ord K μ w n = fourierOrder (column ord) K μ w n := by
  rw [fourierOrder,primitiveIndex,exactOrder]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro u _
  rw [convolutionValueEq ord K μ w (mem_Ico.mp hd).1]

def groupedCoeff (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :=
  if n = 0 then 0 else
    exactOrder false K μ w n + n*exactOrder true K μ w n + third K μ w n

theorem groupedEq (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :
    groupedCoeff K μ w n = rationalCoeff K μ w n := by
  by_cases h : n = 0
  · subst n
    simp [groupedCoeff,rationalCoeff,exactS,both,show pairs 0 = [] from rfl,total]
  rw [groupedCoeff,ite_eq_right h,orderEqFourier,orderEqFourier]
  exact twoOrders K μ w (Nat.pos_of_ne_zero h)

def mainPoles (N n : ℕ) :=
  pack (groupedCoeff (Nat.sqrt N) (weights N) false n)
       (groupedCoeff (Nat.sqrt N) (weights N) true n)

theorem mainPolesEq (N : ℕ) : mainPoles N = mainValue N := by
  funext n
  rw [mainPoles,groupedEq,groupedEq]
  rfl

def byPoles (N n : ℕ) :=
  mainPoles N n + transform N (sparseData N) n

def dyadicPoles (N n : ℕ) :=
  quant (bits N) (quant (bits N) (mainPoles N n) + transform N (sampleQ N) n)

theorem poleCounts :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, countFrom N (byPoles N) n = ((rectangles n).card : ℤ) := by
  have he (N : ℕ) : byPoles N = activeEstimate N := by
    funext k
    rw [byPoles,mainPolesEq]
    rfl
  simp_rw [he]
  exact activeCounts

theorem dyadicPoleCounts :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, countFrom N (dyadicPoles N) n = ((rectangles n).card : ℤ) := by
  have he (N : ℕ) : dyadicPoles N = estimateQ N := by
    funext k
    rw [dyadicPoles,mainPolesEq]
    rfl
  simp_rw [he]
  exact dyadicCounts

#print axioms groupedEq
#print axioms poleCounts
#print axioms dyadicPoleCounts
end Rectangles.Analysis.Poles
