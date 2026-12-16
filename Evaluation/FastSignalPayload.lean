import FastSignalSweep
import FastHybrid

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {g : ℕ}
def payload (N g : ℕ) (T : Tables) : Payload :=
  let bank := Machine.ops N
  let t := Memo.build N
  ⟨(Machine.fastOrder bank t N false).read,(Machine.fastOrder bank t N true).read,
    samples N g T⟩

theorem sameRows (N g : ℕ) (T : Tables) :
    (payload N g T).low = (Machine.hybridInput N).low ∧
    (payload N g T).highOrder = (Machine.hybridInput N).highOrder := ⟨rfl,rfl⟩

theorem ready (hn : 2^32 ≤ N) (hg : accuracy ≤ g) :
    Fast.Ready N (payload N g (tables N g)) :=
  ⟨Machine.fastOrderGood (by omega) false,Machine.fastOrderGood (by omega) true,
    (follows N g _ (grid N)).2.2.2,accurate hn hg le_rfl⟩

end Rectangles.Analysis.Digits.Fast.Signal
