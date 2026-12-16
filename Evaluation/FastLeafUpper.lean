import FastLeafVerify
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far Filter
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

-- Round from the upper endpoint. At a half integer round uses the cell on its right.
def upper (b g : ℕ) (u : Code) : VecZ :=
  let v := u.eval (b+g)
  shrink (2^g) (v.1+1,v.2+1)

theorem upperScalar (x : ℝ) (b : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ v : ℤ, |(v:ℝ)/2^(b+g)-x| ≤ stepSize (b+g) →
      nearest (v+1) (2^g) = round (x*2^b) := by
  let y := x*2^b+1/2
  have hp : 0 < (⌊y⌋:ℝ)+1-y := sub_pos.mpr (Int.lt_floor_add_one y)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (eventually_gt_atTop (2/((⌊y⌋:ℝ)+1-y)))] with g hg
  intro v hv
  have hh : (2:ℝ) < 2^g*((⌊y⌋:ℝ)+1-y) := (div_lt_iff₀ hp).mp hg
  have hd : (0:ℝ) < 2^(b+g) := by positivity
  rw [stepSize,← one_div,abs_le] at hv
  have h₁ := (le_div_iff₀ hd).mp hv.2
  have h₂ := (le_div_iff₀ hd).mp (show x-(v:ℝ)/2^(b+g) ≤ 1/2^(b+g) by linarith only [hv.1])
  rw [sub_mul,div_mul_cancel₀ _ hd.ne',pow_add] at h₁
  rw [sub_mul,div_mul_cancel₀ _ hd.ne',pow_add] at h₂
  rw [nearestEq _ _ (by positivity),round_eq,round_eq]
  push_cast
  change ⌊((v:ℝ)+1)/2^g+1/2⌋ = ⌊y⌋
  have hu : (0:ℝ) < 2^g := by positivity
  apply Int.floor_eq_iff.mpr
  constructor
  · rw [← sub_le_iff_le_add,le_div_iff₀ hu]
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (Int.floor_le y) _) hu.le) ?_
    unfold y
    linarith only [h₂]
  · rw [← lt_sub_iff_add_lt,div_lt_iff₀ hu]
    unfold y at *
    linarith only [hh,h₁]

theorem upperExact {u : Code} {z : ℂ} (h : Good u z) (b : ℕ) :
    ∀ᶠ g : ℕ in atTop, upper b g u = encode b z := by
  filter_upwards [upperScalar z.re b,upperScalar z.im b] with g hr hi
  have he := h.accurate (b+g)
  exact Prod.ext (hr _ ((Complex.abs_re_le_norm _).trans he))
    (hi _ ((Complex.abs_im_le_norm _).trans he))


def upperSource (m n N g : ℕ) (w : Bool) : Source :=
  fun k i a => upper (inputWidth m n N) g (kernel n N w k i a)

def upperCache (N g : ℕ) (w : Bool) : Cache :=
  let m := Catalogue.bitsQ Catalogue.columns
  build N (upperSource m (Nodal.stepsFor m+1) N g w)

noncomputable section
open scoped Classical
def atBits (N g : ℕ) (w : Bool) := upperSource matrixBits orders N g w

theorem digitsEventually (N : ℕ) (k : LeafKey) (i : ℕ) (w : Bool) (hf : ¬poleDigit N k i) :
    ∀ᶠ g : ℕ in atTop, (fun a : Fin orders => atBits N g w k i a.val) = sourceDigits N k w i := by
  simp only [funext_iff,atBits,upperSource,inputEq,sourceDigits]
  exact eventually_all.mpr fun a => upperExact (kernelGood N k w i hf a) _

theorem stepEventually (N : ℕ) (k : LeafKey) (i d j : ℕ) (w p : Bool) :
    ∀ᶠ g : ℕ in atTop, step matrixBits orders N (atBits N g w)
      (phases orders (phaseBits N)) k p d j i = integerStep N k w p d j i := by
  by_cases hp : poleDigit N k i
  · apply Eventually.of_forall
    intro g
    rw [step,ite_eq_left ((Short.nearEq ..).mpr hp)]
    simp [integerStep,hp,increment]
  filter_upwards [digitsEventually N k i w hp] with g hg
  rw [step,ite_eq_right (mt (Short.nearEq ..).mp hp),hg,readPhaseEq,inputEq,phaseEq,keepEq,
    integerStep,decide_eq_false hp]
  rfl

theorem columnEventually (N : ℕ) (k : LeafKey) (d j : ℕ) (w p : Bool) :
    ∀ᶠ g : ℕ in atTop, column matrixBits orders N (atBits N g w)
      (phases orders (phaseBits N)) k p d j = (integerColumn N k w p d j).out := by
  unfold column integerColumn
  change ∀ᶠ g : ℕ in atTop, _ = (Build.fill (0:VecZ)
    (fun i a => integerStep N k w p d j (i+1) + a) (Short.width N)).out
  generalize Short.width N = t
  induction t with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ t ih =>
    filter_upwards [ih,stepEventually N k (t+1) d j w p] with g hg he
    simp only [Build.fill,hg,he]

theorem arrayEventually {α : Type} {n : ℕ} (f : ℕ → Fin n → α) (h : Fin n → α)
    (ha : ∀ i, ∀ᶠ g : ℕ in atTop, f g i = h i) :
    ∀ᶠ g : ℕ in atTop, Array.ofFn (f g) = Array.ofFn h := by
  filter_upwards [eventually_all.mpr ha] with g hg
  exact congrArg Array.ofFn (funext hg)

theorem leafEventually (N : ℕ) (k : LeafKey) (w : Bool) :
    ∀ᶠ g : ℕ in atTop, leaf matrixBits orders N (atBits N g w)
      (phases orders (phaseBits N)) k = integerLeaf N w k := by
  simp only [leaf,Short.tipsEq _ _ w,integerLeaf,Leaf.mk.injEq,true_and]
  apply arrayEventually
  intro d
  apply arrayEventually
  intro j
  filter_upwards [columnEventually N k d j w false,columnEventually N k d j w true] with g h₁ h₂
  exact Prod.ext h₁ h₂

theorem axisEventually {α : Type} (r : ℕ) (f : ℕ → ℤ → α) (h : ℤ → α)
    (ha : ∀ i, ∀ᶠ g : ℕ in atTop, f g i = h i) :
    ∀ᶠ g : ℕ in atTop, axisStore r (f g) = axisStore r h :=
  arrayEventually _ _ fun i => ha (i.val-r : ℤ)

theorem upperCacheExact (N : ℕ) :
    ∃ G : ℕ, ∀ g ≥ G, ∀ w : Bool, upperCache N g w = integerAll N w := by
  apply eventually_atTop.mp
  apply eventually_all.mpr
  intro w
  simp only [upperCache,build,Catalogue.bitsEq,cache,integerAll,phaseEq,verticalEq]
  apply axisEventually
  intro a
  apply axisEventually
  intro b
  apply axisEventually
  intro c
  exact leafEventually N _ w

