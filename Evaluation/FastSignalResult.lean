import FastSignalPayload
import Geometry

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def large (N : ℕ) := Fast.compute N (payload N accuracy (tables N accuracy))

def direct (N : ℕ) := Array.ofFn fun i : Fin N => Rectangles.formula N (i.val+1)

def run (N : ℕ) := if 2^32 ≤ N then large N else direct N

def Correct (N : ℕ) (u : Array ℤ) := u.size = N ∧
  ∀ i < N, u.getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ)

theorem largeCorrect (hn : 2^32 ≤ N) : Correct N (large N) :=
  Fast.computed (by omega) (ready hn le_rfl)

theorem directCorrect (N : ℕ) : Correct N (direct N) := by
  refine ⟨Array.size_ofFn,?_⟩
  intro i hi
  simp only [direct,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,
    Option.getD_some]
  exact Geometry.formulaCounts (by omega)

theorem complete (N : ℕ) : Correct N (run N) := by
  unfold run
  split
  · exact largeCorrect (by assumption)
  · exact directCorrect _

end Rectangles.Analysis.Digits.Fast.Signal
