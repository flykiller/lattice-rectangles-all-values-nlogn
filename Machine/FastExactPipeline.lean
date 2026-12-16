import FastSignalResult
import FastTensorInternal
import WideStorage

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def input (N : ℕ) := Signal.payload N Signal.accuracy (Signal.tables N Signal.accuracy)
def columns (N : ℕ) := Fast.setup N (input N)
def data (N : ℕ) := Front.assemble N N (columns N)
def tables (N : ℕ) := ZTransform.prepared N N (data N)

theorem inputOK (hn : 2^32 ≤ N) : Fast.Ready N (input N) :=
  Signal.ready hn le_rfl

theorem valid (hn : 2^32 ≤ N) : Front.valid N (columns N) :=
  Fast.valid (by omega) (inputOK hn)

theorem certified (hn : 2^32 ≤ N) : ZTransform.contract N (data N) :=
  Front.downstream (by omega) (valid hn)

theorem admissible (hn : 2^32 ≤ N) : ZTransform.admissible N N (tables N) := by
  have hn' : 2 ≤ N := by omega
  have h := valid hn
  obtain ⟨hr,hd⟩ := Seeds.seedsCorrect hn' (high N)
  exact ZTransform.generate hn' le_rfl
    (u := data N) ⟨hr,hd,h.2.2.2.2.1,fun _ hi hu =>
      MainFFT.readBound hn' le_rfl h.2.2.2.2.2 hi hu⟩

theorem beforeRounding (hn : 2^32 ≤ N) (hi : 0 < i) (hu : i ≤ N) :
    ‖combinedValue N (tables N) i - Analysis.target i‖ ≤ 5/16 :=
  finalError (by omega) (admissible hn) hi hu le_rfl

theorem afterRounding (hn : 2^32 ≤ N) :
    FastSieve.exactInput N (coefficients N N (tables N)) :=
  recoverInput (by omega) (admissible hn) le_rfl

theorem inverseWidth (hn : 2^32 ≤ N) :
    ZTransform.width N ≤ 54*precision N+606 ∧ safeTables N (data N) :=
  ⟨(certified hn).2.2.2.2.1,(certified hn).2.2.2.2.2.1⟩

end Rectangles.Analysis.Digits.Fast.Exact
