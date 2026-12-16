import SharedChart
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N sample : ℕ} {C : ChartZ}

def axesZ : Fin 3 → FieldZ := ![oneZ,fun i => (i.1:ℂ),fun i => (i.2:ℂ)]
def weightZ (N : ℕ) (C : ChartZ) (p : Bool) : Fin 3 → ℂ :=
  if p then ![(C.o.1:ℂ)/N.sqrt,(C.s.a:ℂ)/N.sqrt,(C.s.b:ℂ)/N.sqrt] else ![1,0,0]

theorem weightChart (hc : Fits N sample C) (i : VecZ) (hi : i ∈ areaZ C.s) (p : Bool) :
    linearWt axesZ (weightZ N C p) i = wt N p (idx C i) := by
  have he : (idx C i:ℂ) = (abscissa C i:ℂ) := by
    rw [idx,← Int.cast_natCast,Int.toNat_of_nonneg (hc.inside i hi).1.le]
  cases p <;> simp [linearWt,axesZ,weightZ,Fin.sum_univ_succ,oneZ,wt,he,abscissa,projZ]
  ring

def mainRead (N sample : ℕ) (C : ChartZ) (w p : Bool) :=
  linearRead C.s (frameChart N sample C) axesZ (weightZ N C p) w (growthR N)
    (diffZ N (offZ N sample C)) (diffZ N (slZ N sample C)) (scaleZ N sample C)

theorem mainBudget (hN : 2 ≤ N) (hc : Fits N sample C) (w p : Bool) :
    let T := retained C.s (frameChart N sample C)
    ‖mainRead N sample C w p - ∑ i ∈ T, targetRow N sample w p (idx C i)‖ ≤
      T.card * (tolerance N sample / N.sqrt) := by
  let a := offZ N sample C
  let b := slZ N sample C
  let h := scaleZ N sample C
  have hh (i : VecZ) (hi : i ∈ areaZ C.s) :
      ‖oneZ i‖ ≤ 1 ∧ ‖secondZ C.s.B i‖ ≤ 1 ∧ ‖linearWt axesZ (weightZ N C p) i‖ ≤ 1 ∧
      1/(N:ℝ) ≤ ‖h*boxForm C.s.A C.s.B a b i‖ ∧
      ‖h*boxForm C.s.A C.s.B a b i‖ ≤ 1/(16*growthR N) := by
    obtain ⟨hl,hr,hu⟩ := hc.inside i hi
    rw [weightChart hc i hi p,chartPhase hc i hi]
    exact ⟨by simp [oneZ],secondSmall (mem_filter.mp hi).1,wtBound _ _ hr,
      minPhase hN _ (by unfold idx; omega) _,hu⟩
  have he := meshBudget hN sample C.s oneZ (secondZ C.s.B) (firstZ C.s.A)
    axesZ (weightZ N C p) w a b h hh
  intro T
  have ht : ∑ i ∈ T, targetRow N sample w p (idx C i) =
      ∑ i ∈ T, linearWt axesZ (weightZ N C p) i * kernel w (h*boxForm C.s.A C.s.B a b i) := by
    apply sum_congr rfl
    intro i hi
    have hu : i ∈ areaZ C.s := (mem_filter.mp hi).1
    rw [weightChart hc i hu p,chartPhase hc i hu,kernel,phaseEq,targetRow,source]
  rw [ht]
  exact he

def chartSet (C : ChartZ) := (areaZ C.s).image (idx C)
def chartRead (N sample : ℕ) (C : ChartZ) (w p : Bool) :=
  mainRead N sample C w p + stripValue N sample w p (residualIndices N sample C)

set_option maxHeartbeats 800000 in
theorem chartBudget (hN : 2 ≤ N) (hc : Fits N sample C) (w p : Bool) :
    ‖chartRead N sample C w p - ∑ i ∈ chartSet C, targetRow N sample w p i‖ ≤
      (chartSet C).card * (tolerance N sample / N.sqrt) := by
  let F := frameChart N sample C
  let U := retained C.s F
  let V := skipped C.s F
  have hv : V ⊆ areaZ C.s := filter_subset _ _
  have hin : Set.InjOn (idx C) ↑V := hc.distinct.mono (by exact hv)
  have he (i : ℕ) (hi : i ∈ residualIndices N sample C) :
      0 < i ∧ i ≤ N.sqrt ∧ ‖phaseAt N sample i (tag (angle N sample) i)‖ ≤ 1/(16*growthR N) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hr,hu⟩ := hc.inside j (hv hj)
    rw [chartTag hc _ (hv hj)]
    exact ⟨by unfold idx; omega,hr,hu⟩
  have hrow := mirrorsError hN (chartMirrors hc) he w p
  have hrs : residualIndices N sample C = V.image (idx C) := rfl
  rw [hrs,sum_image hin,card_image_of_injOn hin] at hrow
  have hh : V = areaZ C.s \ U := by
    ext i
    simp only [V,U,skipped,retained,mem_sdiff,mem_filter]; tauto
  have hs : U ⊆ areaZ C.s := filter_subset _ _
  have hc' : U.card+V.card = (areaZ C.s).card := by
    rw [hh,add_comm,card_sdiff_add_card_eq_card hs]
  let g := fun i => targetRow N sample w p (idx C i)
  have heq : ∑ i ∈ chartSet C, targetRow N sample w p i = (∑ i ∈ U, g i) + ∑ i ∈ V, g i := by
    rw [chartSet,sum_image hc.distinct,hh,add_comm,sum_sdiff hs]
  have hcard : (chartSet C).card = U.card + V.card := by
    rw [chartSet,card_image_of_injOn hc.distinct,hc']
  rw [heq,hcard,Nat.cast_add,add_mul,chartRead,add_sub_add_comm]
  exact norm_add_le_of_le (mainBudget hN hc w p) hrow
end Rectangles.Analysis.Line
