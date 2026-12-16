import FastLayout
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Line.ZTransform Poles Finset Blue
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {e n N d : ℕ}

def both (n : ℕ) (f : Bool → ℕ → Code) := max (cap n (f false)) (cap n (f true))
def along (t : Layout e) (f : U e → Code) (r : Bool) (k : ℕ) := f (point t (r,k))
def pairData (t : Layout e) (f g : U e → Code) (b : ℕ) :=
  let x := along t f
  let y := along t g
  let row := pairRow t.n (both t.n x) (both t.n y) (b+3) x y
  let v := row false
  let w := row true
  fun u =>
    let p := slot t u
    shrink (2^3) (load (if p.1 then w else v) p.2)

def cachePair (t : Layout e) (f g : U e → Code) (H : ℕ) : U e → Code :=
  let v := pairData t f g H
  let M := (unitList e).length * ((both t.n (along t f)+1)*(both t.n (along t g)+1))
  fun u => Cached.stored ⟨M,fun b => pairData t f g b u⟩ H (v u)

variable {t : Layout e} {f g : U e → Code} {X Y : U e → ℂ}
theorem alongGood (t : Layout e) (h : ∀ u, Good (f u) (X u)) (r : Bool) :
    Signal t.n (both t.n (along t f)) (along t f r) (fun k => X (coord t.sign t.base r k)) := by
  have hh : ∀ k < t.n, Good (along t f r k) (X (coord t.sign t.base r k)) := fun _ _ => h _
  refine ⟨hh,fun i hi => ((asSignal hh).cap i hi).trans (add_le_add_left ?_ _)⟩
  apply Nat.cast_le.mpr
  cases r
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem alongBound (ht : LayoutOK t) (h : ∀ u, Good (f u) (X u)) (u : U e) :
    ‖X u‖ ≤ (both t.n (along t f):ℝ)+1 := by
  obtain ⟨hk,hu⟩ := ht.right u
  have h₁ := (alongGood t h (slot t u).1).cap _ hk
  change ‖X (point t (slot t u))‖ ≤ _ at h₁
  rw [hu] at h₁
  exact h₁

theorem pairDataGood (he : 0 < e) (ht : LayoutOK t) (hf : ∀ u, Good (f u) (X u))
    (hg : ∀ u, Good (g u) (Y u)) (u : U e) (b : ℕ) :
    ‖unpack b (pairData t f g b u) - convolve X Y u‖ ≤ stepSize b := by
  obtain ⟨hk,hu⟩ := ht.right u
  have ha := pairGood he ht.chart (b+3) (alongGood t hf) (alongGood t hg) (slot t u).1 hk
  change coord t.sign t.base (slot t u).1 (slot t u).2 = u at hu
  rw [hu] at ha
  unfold pairData
  dsimp only
  rw [shrinkEq b 3]
  apply rounded
  have hb := precisionStep b 3 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hb
  cases hr : (slot t u).1 <;> rw [hr] at ha <;> exact ha.trans hb

theorem cachePairGood (he : 0 < e) (ht : LayoutOK t) (hf : ∀ u, Good (f u) (X u))
    (hg : ∀ u, Good (g u) (Y u)) (H : ℕ) (u : U e) :
    Good (cachePair t f g H u) (convolve X Y u) := by
  unfold cachePair
  apply Cached.storedGood _ _ _ (pairDataGood he ht hf hg u H)
  refine ⟨?_,pairDataGood he ht hf hg u⟩
  simp only [convolve,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hc : (units e).card = (unitList e).length := by
    rw [← unitsEq he,List.toFinset_card_of_nodup (unitNodup _)]
  refine (norm_sum_le _ _).trans ?_
  rw [← hc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul (alongBound ht hf _) (alongBound ht hg _) (norm_nonneg _) (by positivity)

end Rectangles.Analysis.Digits.Fast.Machine
