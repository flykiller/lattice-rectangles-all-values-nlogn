import Cells
noncomputable section
namespace Rectangles.Analysis.Far
open Safe Geometry Finset
open scoped Classical
variable {N s b : ℕ} {H D : ℝ}

def demand (N s : ℕ) (H : ℝ) (w : Bool) :=
  2 * Nat.sqrt N * capF w H / tolerance N s
def peak (N : ℕ) (H : ℝ) :=
  (range (grid N)).sup (fun s => ⌈max (demand N s H false) (demand N s H true)⌉₊)
def exponent (N : ℕ) (H : ℝ) := (Nat.clog 2 (peak N H)+93)/94
def radiusFor (N : ℕ) (H : ℝ) := 4 * (2:ℝ)^exponent N H
def choose (N : ℕ) (H : ℝ) : CellPlan :=
  let d := radiusFor N H
  ⟨(2:ℝ)^Nat.clog 2 ⌈(Nat.sqrt N:ℝ)*d/H⌉₊,H,d⟩

theorem peakBound (hs : s < grid N) (H : ℝ) (w : Bool) :
    demand N s H w ≤ ((2:ℝ)^exponent N H)^94 := by
  have ha : demand N s H w ≤ max (demand N s H false) (demand N s H true) := by
    cases w
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine (ha.trans (Nat.le_ceil _)).trans ?_
  have hb : ⌈max (demand N s H false) (demand N s H true)⌉₊ ≤ peak N H :=
    le_sup (f := fun t => ⌈max (demand N t H false) (demand N t H true)⌉₊) (mem_range.mpr hs)
  rw [← pow_mul]
  have hc : peak N H ≤ (2:ℕ)^(exponent N H * 94) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (pow_le_pow_right₀ (by decide) (by unfold exponent; omega))
  exact_mod_cast hb.trans hc

theorem planValid (N : ℕ) (hp : 0 < H) : valid N (choose N H) := by
  have hd : 2 ≤ radiusFor N H := by
    unfold radiusFor
    linarith [one_le_pow₀ (n := exponent N H) (by norm_num : (1:ℝ) ≤ 2)]
  unfold valid choose
  dsimp only
  refine ⟨by positivity,hp,hd,?_⟩
  rw [← div_le_iff₀' hp]
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈(Nat.sqrt N:ℝ)*radiusFor N H/H⌉₊

theorem withinBudget (hs : s < grid N) (hp : 0 < H) (hb : b ≤ Nat.sqrt N) (w : Bool) :
    b * budgetCell (radiusFor N H) H w ≤ tolerance N s := by
  have he := peakBound hs H w
  have ht := tolPos N s
  rw [demand,div_le_iff₀ ht] at he
  have hc : 0 ≤ capF w H := by unfold capF; split <;> positivity
  have hh : 2*(b:ℝ)*capF w H ≤ 2*(Nat.sqrt N:ℝ)*capF w H := by gcongr
  rw [budgetCell,radiusFor,show (4:ℝ)/(4*2^exponent N H) = ((2:ℝ)^exponent N H)⁻¹ by field_simp,inv_pow]
  let a := ((2:ℝ)^exponent N H)^94
  change (b:ℝ)*(2*a⁻¹*capF w H) ≤ _
  rw [show (b:ℝ)*(2*a⁻¹*capF w H) = 2*b*capF w H/a by ring,div_le_iff₀ (by unfold a; positivity)]
  exact (hh.trans he).trans_eq (mul_comm _ _)

theorem noFallback (hs : s < grid N) (hp : 0 < H) (hb : b ≤ Nat.sqrt N) (w p : Bool) (l : ℕ) :
    entry N s w p (choose N H) l b =
      block N s (choose N H).J H w (wt N p) (Ioc l b) := by
  exact ite_eq_left ⟨planValid N hp,hb,withinBudget hs hp hb w⟩

def refined (N : ℕ) (R : ℝ) : Plans :=
  fun m => choose N (R/(2*(max 1 m:ℕ)))
theorem refinedCorrect (R : ℝ) {n : ℕ} (hn : n ≤ N) :
    cellCount N (refined N R) n = ((rectangles n).card : ℤ) := cellCountCorrect _ hn
end Rectangles.Analysis.Far
