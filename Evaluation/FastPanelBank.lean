import FastPanelFineCertificate

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {B H : ℕ}

def makeBank (N H : ℕ) : Single.Bank :=
  ⟨Single.makeColumn (2*N+1) H (Ladder.raise (radialCode N)),
    Single.makeColumn (grid N) H (phase (grid N))⟩

def takePoint (N H : ℕ) (T : Single.Bank) (i j : ℕ) :=
  Digits.mul (Single.frozen H (T.magnitudes.getD i 0))
    (Single.frozen H (T.rotations.getD (j%grid N) 0))

theorem bankSize (N H : ℕ) :
    (makeBank N H).magnitudes.size + (makeBank N H).rotations.size = 2*N+1+grid N := by
  simp only [makeBank,Single.makeColumn,Array.size_ofFn]

theorem readDigits {a : Digits.Code} (ha : Good a x) (hx : ‖x‖ ≤ 1) (hb : B+2 ≤ H) :
    Tracked B (Single.frozen H (a.eval H)) x :=
  Tracked.frozen (k := 1) (ha.accurate H) (by rwa [Nat.cast_one]) hb

theorem pointBound (N H i j : ℕ) (T : Single.Bank) : (takePoint N H T i j).bound = 1 := rfl

theorem pointRead (hn : 2 ≤ N) (hi : i ≤ 2*N) (j : ℕ) (hb : B+6 ≤ H) :
    Tracked B (takePoint N H (makeBank N H) i j) ((boosted N:ℂ)^i * root (grid N)^j) := by
  rw [← wrap N j]
  have hw : B+4+2 ≤ H := by omega
  have hr := readDigits (Ladder.correct (radialGood' hn) (radial N) i)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (radial N)) hw
  have hg := readDigits (goodPhase (gridAll N).1 (j%grid N))
    (by rw [norm_pow,unitRoot,one_pow]) hw
  simp only [takePoint,makeBank,Single.columnEq _ _ _ (Nat.lt_succ_of_le hi),
    Single.columnEq _ _ _ (Nat.mod_lt j (gridAll N).1)]
  exact hr.product hg (by
    simp only [Single.frozen,show extra (1+1+1) = 4 from Nat.clog_pow 2 4 (by decide),le_refl])

end Rectangles.Analysis.Digits.Fast.Panel
