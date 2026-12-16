import FastSignalAccuracy
import CachedScan

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {g : ℕ}
def sample (N g : ℕ) (T : Tables) (s : ℕ) (ids : List ℕ) :=
  ZTransform.shrink (2^slack N) (ids.map (term N g T s)).sum

theorem finishError (hn : 2^32 ≤ N) (hs : s < grid N) (hg : accuracy ≤ g) :
    let a := ∑ j ∈ keys N s, term N g (tables N g) s j
    ‖unpack (workBits N) (ZTransform.shrink (2^slack N) a) - prunedData N s‖ ≤
      2*stepSize (workBits N) := by
  intro a
  rw [ZTransform.shrinkEq (workBits N)]
  have he : ‖unpack (workBits N) (encode (workBits N) (unpack (bits N) a)) -
      unpack (bits N) a‖ ≤ 3/4 * stepSize (workBits N) :=
    ZTransform.quantTight _ _
  have ht := norm_sub_le_norm_sub_add_norm_sub (unpack (workBits N) (encode (workBits N) (unpack (bits N) a)))
    (unpack (bits N) a) (prunedData N s)
  apply ht.trans
  apply (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ (value N s) _).trans
    (add_le_add (totalError hn hs hg) (valueError hn hs)))).trans
  have hp : 0 ≤ stepSize (workBits N) := by unfold stepSize; positivity
  linarith

theorem sumSelected (hn : 2 ≤ N) (hs : s < grid N) {l : List Sweep.Event}
    (h : Sweep.Valid N (s+1) l) (f : ℕ → VecZ) :
    ((l.map Prod.fst).map f).sum = ∑ j ∈ keys N s, f j := by
  rw [(Sweep.selected hn hs h).map f |>.sum_eq,Safe.keys,← chosenSet hn s]
  exact (List.sum_toFinset f ((List.nodup_range.filter _).filter _)).symm

theorem sampleGood (hn : 2^32 ≤ N) (hs : s < grid N) (hg : accuracy ≤ g) {l : List Sweep.Event}
    (h : Sweep.Valid N (s+1) l) :
    ‖unpack (workBits N) (sample N g (tables N g) s (l.map Prod.fst)) - prunedData N s‖ ≤
      2*stepSize (workBits N) := by
  rw [sample,sumSelected (by omega) hs h]
  exact finishError hn hs hg

end Rectangles.Analysis.Digits.Fast.Signal
