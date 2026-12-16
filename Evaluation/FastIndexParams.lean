import FastIndexPass

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N e x i k : ℕ} {M T : Mem w}

open Line Line.Fixed Level Transfer Assignment

/-- The level parameters are fixed for the whole table. The two
    endpoints are stored separately and copied to slot 10 in turn. -/
structure ParametersAt (N x : ℕ) (M : Mem w) : Prop where
  sample : M 9 = (x:Word w)
  grid : M 14 = (gridShift N:Word w)
  exponent : ∀ i, 2 ≤ i → i ≤ 4 → M (21+i) = (shiftAt N i:Word w)
  stride : ∀ i, 2 ≤ i → i ≤ 4 → M (24+i) = (Level.slots N (Level.width N i):Word w)

theorem ParametersAt.agree (h : ParametersAt N x M)
    (h9 : T 9 = M 9) (h14 : T 14 = M 14)
    (hi : ∀ i, 23 ≤ i → i ≤ 28 → T i = M i) : ParametersAt N x T := by
  refine ⟨h9.trans h.sample,h14.trans h.grid,?_,?_⟩
  · intro j hj hj'
    exact (hi _ (by omega) (by omega)).trans (h.exponent j hj hj')
  · intro j hj hj'
    exact (hi _ (by omega) (by omega)).trans (h.stride j hj hj')

theorem Keep.params (hp : Keep k M T) (hk : 30 ≤ k) (h : ParametersAt N x M) :
    ParametersAt N x T :=
  h.agree hp.1 hp.2.2.1 (fun i _ _ ↦ hp.2.2.2 i (by omega) (by omega))

def lowerPass (i k : ℕ) := pass (21+i) (21+(i+1)) (24+i) k
def upperPass (k : ℕ) := pass 25 14 28 k

theorem lowerResult (hn : 2^32 ≤ N) (hw : 7*precision N ≤ w) (hx : x < grid N)
    (he : e ≤ N.sqrt) (hp : ParametersAt N x M) (h10 : M 10 = (e:Word w))
    (hk : 30 ≤ k) (hi : 2 ≤ i) (hi' : i ≤ 3) :
    SavedIndex N x (Level.width N i) (Level.width N (i+1)) e k
      (execute M (lowerPass i k)) := by
  obtain ⟨hd,hs⟩ := layerWidth hn hi (by omega)
  exact passSpec (i:=21+i) (j:=21+(i+1)) (z:=24+i) hn hw hx he hd hs (shiftRoom hn hw hi (by omega))
    (shiftRoom hn hw (by omega : 2 ≤ i+1) (by omega)) (by omega) (by omega) hk
    hp.sample h10 hp.grid (hp.exponent i hi (by omega)) (hp.exponent _ (by omega) (by omega))
    (hp.stride i hi (by omega)) Iff.rfl

theorem upperResult (hn : 2^32 ≤ N) (hw : 7*precision N ≤ w) (hx : x < grid N)
    (he : e ≤ N.sqrt) (hp : ParametersAt N x M) (h10 : M 10 = (e:Word w))
    (hk : 30 ≤ k) :
    SavedIndex N x (Level.width N 4) 0 e k (execute M (upperPass k)) := by
  obtain ⟨hd,hs⟩ := layerWidth hn (by decide : 2 ≤ 4) le_rfl
  have hg := (indexRoom hn hx hs hw).2.1
  exact passSpec (i:=25) (j:=14) (z:=28) hn hw hx he hd hs (shiftRoom hn hw (by decide) le_rfl) hg le_rfl
    (by decide : 14 ≤ 28) hk hp.sample h10 hp.grid (hp.exponent 4 (by decide) le_rfl)
    hp.grid (hp.stride 4 (by decide) le_rfl) (highShift he _)

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
