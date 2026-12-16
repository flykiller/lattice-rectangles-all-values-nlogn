import FastLeafBoundary
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c g : ℕ} {w p : Bool}

open Filter Finset _root_.Rectangles.Analysis.Tree

theorem allOK {f : ℕ → Bool} (h : ∀ i < n, f i = true) : allBelow f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true]
    exact ⟨h _ (by omega),ih (fun i hi => h i (by omega))⟩

theorem axisAll {f : ℤ → Bool} (h : ∀ x ∈ axisZ n, f x = true) : axisOK n f = true := by
  apply allOK
  intro i hi
  apply h
  rw [axisZ,mem_Icc]
  omega

theorem rowOK {t : Array VecZ} {k : LeafKey}
    (h : ∀ a : Fin orders, Point (ranges N g w k i a)) :
    fitsRow matrixBits orders N g w k i t = true := by
  apply allOK
  intro d _
  apply allOK
  intro j _
  simp only [tabGet _ _ (Fin.isLt _),inputEq,Bool.and_eq_true]
  exact ⟨pointProjects _ _ _ _ _ _ h _,pointProjects _ _ _ _ _ _ h _⟩

def tieInCache (N : ℕ) (w : Bool) : Prop :=
  ∃ k ∈ leafKeys N, ∃ i : Fin (Short.width N), ¬ poleDigit N k (i.val+1) ∧
    ∃ a : Fin orders,
      let z := leafTerm N k w (i.val+1) (Nodal.fixed a)
      HalfAt (inputBits N) z.re ∨ HalfAt (inputBits N) z.im

theorem fitsEventually (h : ¬ tieInCache N w) :
    ∀ᶠ g : ℕ in atTop, fitsCache N g w = true := by
  have hv : ∀ᶠ g : ℕ in atTop, ∀ k ∈ (↑(leafKeys N) : Set LeafKey),
      ∀ i : Fin (Short.width N), fitsRow matrixBits orders N g w k (i.val+1) (standardPhases N) = true ∨
        Short.near N k (i.val+1) = true := by
    apply (eventually_all_finite (leafKeys N).finite_toSet).mpr
    intro k hk
    apply eventually_all.mpr
    intro i
    by_cases hp : poleDigit N k (i.val+1)
    · exact Eventually.of_forall fun _ => Or.inr ((Short.nearEq ..).mpr hp)
    have hx : ∀ᶠ g : ℕ in atTop, ∀ a : Fin orders, Point (ranges N g w k (i.val+1) a) := by
      apply eventually_all.mpr
      intro a
      exact pointEventually (kernelGood N k w _ hp a) _ (fun ht => h ⟨k,hk,i,hp,a,ht⟩)
    exact hx.mono fun _ ha => Or.inl (rowOK ha)
  filter_upwards [hv] with g hg
  simp only [fitsCache,Catalogue.bitsEq,phaseEq,verticalEq]
  apply axisAll
  intro a ha
  apply axisAll
  intro b hb
  apply axisAll
  intro c hc
  let k := ((a,b),(c,(leafDigit N (Line.leafB N 0)).2))
  have hk : k ∈ leafKeys N :=
    mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,mem_product.mpr ⟨hc,mem_singleton_self _⟩⟩
  apply allOK
  intro i hi
  rw [Bool.or_eq_true]
  exact (hg k hk ⟨i,hi⟩).symm

theorem termination (h : ¬ tieInCache N w) : ∃ g, fitsCache N g w = true :=
  (fitsEventually h).exists

def adapt (N : ℕ) (w : Bool) (h : ¬ tieInCache N w) : Cache :=
  upperCache N (firstFit N w (termination h)) w

theorem adaptEq (h : ¬ tieInCache N w) : adapt N w h = integerAll N w :=
  guardedExact (Nat.find_spec (termination h))

theorem failedSearch (h : ∀ g, fitsCache N g w = false) : tieInCache N w := by
  by_contra ht
  obtain ⟨g,hg⟩ := termination ht
  simp [h] at hg

