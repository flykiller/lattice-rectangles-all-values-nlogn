import FastLedgerSpectrum

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Spectrum
open Line.ZTransform

namespace Job
variable {r : Job}

theorem lane (hj : j ≤ r.depth) (hi : i < r.length) : i / r.stride j < 2^j := by
  rwa [Nat.div_lt_iff_lt_mul (r.stridePos _),← lengthAt hj]

theorem address (hj : j ≤ r.depth) (ha : a < r.stride j) (hk : k < 2^j) :
    a + r.stride j*k < r.length := by
  rw [lengthAt hj,Nat.mul_comm (2^j)]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ hk)
  rw [Nat.mul_succ];omega

theorem butterfly (hj : j < r.depth) (hi : i < r.length) :
    let q := r.stride (j+1)
    let f := i/q
    let a := i%q
    let k := f%2^j
    load (r.level (j+1)) i = shrink (2^r.bits) (mac (2^r.bits)
      (load (r.level j) (a+r.stride j*k))
      (ZTransform.phase r.period r.roots (q*f))
      (load (r.level j) (a+q+r.stride j*k))) := by
  intro q f a k
  have ha : a < q := Nat.mod_lt _ (r.stridePos _)
  have he : r.stride j = q*2 := half hj
  have hk : k < 2^j := Nat.mod_lt _ (by positivity)
  have hf : f < 2^j*2 := by rw [← pow_succ]; exact lane hj hi
  rw [locate hj.le (show a < r.stride j from by omega) hk,
    locate hj.le (show a+q < r.stride j from by omega) hk,he,read hi]
  change load (r.branch (j+1) a q) f = _
  have hs : f < (r.branch j a (q*2)).size*2 := by rw [size];exact hf
  unfold branch at hs ⊢
  rw [ZTransform.build]
  dsimp only
  rw [ZTransform.loadFn _ hs]
  simp only [(charges _ _ _ _ j a (q*2)).1]
  rfl
end Job
end Spectrum
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
