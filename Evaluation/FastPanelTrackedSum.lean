import FastPanelTrackedProduct

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {a : ℕ → Digits.Code} {f : ℕ → ℂ} {B H : ℕ}

namespace Tracked

theorem sum (h : ∀ i < d, Tracked H (a i) (f i)) (ht : B+extra d ≤ H) :
    Tracked B (Digits.combine (List.range d) a) (∑ i ∈ range d, f i) := by
  let c := fun i ↦ ideal H (a i) (f i)
  have hc : Good (Digits.combine (List.range d) c) (∑ i ∈ range d, f i) := by
    apply summed List.nodup_range (by ext; simp)
    exact fun i hi ↦ (h _ (mem_range.mp hi)).good
  refine ⟨hc.bounded,?_⟩
  intro i hi
  simpa only [Digits.combine,List.length_range,c,ideal,
    ite_eq_left (by omega : i+extra d ≤ H)] using hc.accurate i

theorem constBound (a : ℕ → Digits.Code) (hm : ∀ i < d, (a i).bound = k) :
    (Digits.combine (List.range d) a).bound = d*k := by
  have he : (List.range d).map (fun i ↦ (a i).bound) =
      (List.range d).map (fun _ ↦ k) := by
    apply List.map_congr_left
    exact fun i hi ↦ hm i (List.mem_range.mp hi)
  simp only [Digits.combine,he]
  simp

end Tracked

end Rectangles.Analysis.Digits.Fast.Panel
