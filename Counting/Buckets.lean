import UnitConvolution
import ThirdOrder

noncomputable section
namespace Rectangles.Analysis.Poles
open Finset
open scoped Classical

/-- ord = false selects p₁, ord = true selects p₂. -/
def column (ord : Bool) : Column := if ord then p2 else p1
def partner (ord w : Bool) := if w && !ord then moment else geom
def index (d a j : ℕ) := (if d ∣ a then j else a) % d

def multiplier (ord w : Bool) (d a j : ℕ) : ℂ :=
  if d ∣ a then
    if d ∣ j then 0
    else if ord then (if w then 1/(a:ℂ)^2 else 0)
         else if w then -(j:ℂ)/(a:ℂ)^2 else 1/(a:ℂ)
  else if d ∣ j ∧ ord = false then 1/(j:ℂ) else 0

def fixedTerm (ord w : Bool) (d a j : ℕ) :=
  if d ∣ a ∧ d ∣ j then column ord w a j 1 else 0

theorem factorColumn {d : ℕ} {r : ℂ} (hr : IsPrimitiveRoot r d)
    (ord w : Bool) (a j : ℕ) :
    column ord w a j r =
      fixedTerm ord w d a j + multiplier ord w d a j * partner ord w (r^index d a j) := by
  have he (k : ℕ) : r^(k%d) = r^k := by rw [hr.eq_orderOf]; exact pow_mod_orderOf _ _
  have hx := hr.pow_eq_one_iff_dvd a
  have hy := hr.pow_eq_one_iff_dvd j
  by_cases ha : d ∣ a <;> by_cases hj : d ∣ j <;> cases ord <;> cases w <;>
    simp [column,p1,p2,partner,fixedTerm,multiplier,index,he,hx,hy,ha,hj] <;> ring

def scanPairs (K d : ℕ) :=
  (directions K).filter (fun p => d ∣ p.1 ∨ d ∣ p.1+p.2)
def fixedSum (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (d : ℕ) :=
  ∑ p ∈ scanPairs K d, scalar μ K w p * fixedTerm ord w d p.1 (p.1+p.2)
def bucket (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (d k : ℕ) :=
  ∑ p ∈ (scanPairs K d).filter (fun p => index d p.1 (p.1+p.2) = k),
    scalar μ K w p * multiplier ord w d p.1 (p.1+p.2)

theorem weightAtZero (ord w : Bool) (d a j : ℕ) (h : index d a j = 0) :
    multiplier ord w d a j = 0 := by
  by_cases ha : d ∣ a
  · have hj : d ∣ j := Nat.dvd_of_mod_eq_zero (by simpa [index,ha] using h)
    simp [multiplier,ha,hj]
  · have hf : d ∣ a := Nat.dvd_of_mod_eq_zero (by simpa [index,ha] using h)
    exact (ha hf).elim

theorem collectBucket {d : ℕ} {r : ℂ} (hd : 0 < d) (hr : IsPrimitiveRoot r d)
    (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (w : Bool) :
    collect (column ord) K μ w r = fixedSum ord K μ w d +
      ∑ k ∈ Ico 1 d, bucket ord K μ w d k * partner ord w (r^k) := by
  have hs : collect (column ord) K μ w r =
      ∑ p ∈ scanPairs K d, scalar μ K w p * column ord w p.1 (p.1+p.2) r := by
    symm
    apply sum_filter_of_ne
    intro p _ h
    by_contra e
    rw [not_or] at e
    rw [factorColumn hr] at h
    simp [multiplier,fixedTerm,e.1,e.2] at h
  have hb : (∑ k ∈ Ico 1 d, bucket ord K μ w d k * partner ord w (r^k)) =
      ∑ p ∈ scanPairs K d, scalar μ K w p *
        multiplier ord w d p.1 (p.1+p.2) * partner ord w (r^index d p.1 (p.1+p.2)) := by
    simp only [bucket,sum_mul,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp only [ite_mul,zero_mul]
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i h
      have hx : index d p.1 (p.1+p.2) < d := Nat.mod_lt _ hd
      rw [mem_Ico] at h
      rw [weightAtZero ord w _ _ _ (by omega),mul_zero,zero_mul]
  rw [hs,hb,fixedSum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [factorColumn hr,mul_add,mul_assoc]

def convolutionValue (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (d : ℕ) (u : U d) :=
  fixedSum ord K μ w d +
    ∑ e ∈ divisors d, block d e (bucket ord K μ w d) (partner ord w) u

theorem primitivePhaseOrder {d : ℕ} (hd : 0 < d) (u : U d) :
    IsPrimitiveRoot (primitivePhase u) d :=
  (primitiveRoot hd).pow_of_coprime _ (valCoprime u)

theorem convolutionValueEq (ord : Bool) (K : ℕ) (μ : ℕ → ℝ) (w : Bool)
    {d : ℕ} (hd : 0 < d) (u : U d) :
    convolutionValue ord K μ w d u = collect (column ord) K μ w (primitivePhase u) := by
  rw [collectBucket hd (primitivePhaseOrder hd u),unitConvolution]
  rfl

#print axioms convolutionValueEq
end Rectangles.Analysis.Poles
