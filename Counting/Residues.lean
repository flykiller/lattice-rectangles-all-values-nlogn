import LocalPoles
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset
open scoped Classical

variable {a j n K : ℕ}

theorem extendSum (F : Finset ℂ) (ha : 0 < a) (hs : roots a ⊆ F) (f : ℂ → ℂ) :
    (∑ r ∈ roots a, f r) = ∑ r ∈ F, if r^a = 1 then f r else 0 := by
  have he : roots a = F.filter (fun r => r^a = 1) := by
    ext r
    rw [mem_filter,← rootMem ha]
    exact ⟨fun h => ⟨hs h,h⟩,And.right⟩
  rw [he,sum_filter]

theorem residueLevel (w : Bool) (ha : 0 < a) (hj : 0 < j) (hn : 0 < n)
    (F : Finset ℂ) (hs : roots a ⊆ F) (ht : roots j ⊆ F) :
    level w a j n = ∑ r ∈ F, wave r n * principal w a j n r := by
  have h (r : ℂ) (hr : r ∈ roots a) :
      (∑ u ∈ roots j, mode w n r u) =
      (∑ u ∈ roots j, first w n r u) + ∑ u ∈ roots j, second w n u r := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ hu => modeSplit w hn (rootNZ ha hr) (rootNZ hj hu)
  rw [levelModes w ha hj n,sum_congr rfl h,sum_add_distrib,
    sum_comm (f := fun r u => second w n u r),
    extendSum F ha hs,extendSum F hj ht,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun r _ => localTable w ha hj n r

def frequencies (K : ℕ) := (Ico 1 (4*K)).biUnion roots
def directions (K : ℕ) := (pairs (2*K-1)).toFinset
def scalar (μ : ℕ → ℝ) (K : ℕ) (w : Bool) (p : Pair) :=
  (phi K μ p.1 : ℂ) * factor w p

theorem included {p : Pair} (hp : p ∈ directions K) :
    0 < p.1 ∧ 0 < p.1+p.2 ∧ roots p.1 ⊆ frequencies K ∧
      roots (p.1+p.2) ⊆ frequencies K := by
  simp only [directions,List.mem_toFinset,memPairs] at hp
  have he (d : ℕ) (hd : d ∈ Ico 1 (4*K)) : roots d ⊆ frequencies K :=
    fun _ h => mem_biUnion.mpr ⟨d,hd,h⟩
  exact ⟨by omega,by omega,he _ (mem_Ico.mpr (by omega)),he _ (mem_Ico.mpr (by omega))⟩

abbrev Column := Bool → ℕ → ℕ → ℂ → ℂ
def collect (P : Column) (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (r : ℂ) :=
  ∑ p ∈ directions K, scalar μ K w p * P w p.1 (p.1+p.2) r

def poleSum (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :=
  ∑ r ∈ frequencies K, wave r n *
    (collect p1 K μ w r + n*collect p2 K μ w r + (n:ℂ)^2/2*collect p3 K μ w r)

/-- Equation (9), proved using only finite character sums. -/
theorem equation9 (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (hn : 0 < n) :
    rationalCoeff K μ w n = poleSum K μ w n := by
  have h (p : Pair) (hp : p ∈ directions K) :
      (phi K μ p.1 : ℂ) * layerEntry w p n =
        ∑ r ∈ frequencies K, scalar μ K w p * (wave r n*principal w p.1 (p.1+p.2) n r) := by
    obtain ⟨ha,hj,hs,ht⟩ := included hp
    rw [layerEntry,residueLevel w ha hj hn _ hs ht,← mul_assoc,← mul_sum,scalar]
  rw [rationalEntries,← show directions K = (pairs (2*K-1)).toFinset from rfl,sum_congr rfl h,sum_comm]
  unfold poleSum
  apply sum_congr rfl
  intro r _
  simp only [collect,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  unfold principal
  ring

#print axioms equation9
end Rectangles.Analysis.Poles
