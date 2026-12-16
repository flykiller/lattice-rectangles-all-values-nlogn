import FastIndexCore
import FastReaderBounds

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level Transfer
variable {N M L D B n s : ℕ}

-- With both axes zero the tie rule keeps the original orientation.
theorem unrotatedEntry (hn : 2^32 ≤ N) (hm : 151*precision N ≤ M)
    (d D : ℕ) (i : Fin (N.sqrt/d)) (j : Fin (slots N d))
    (hf : Strip.flat (entryChart N d D i j) ≠ true) :
    ValidBox M (entryChart N d D i j) := by
  have h : ValidBox (151*precision N) (entryChart N d D i j) := by
    simpa [Box.orient, Box.axisA, Box.axis] using entryBox hn d D i j hf 0 0
  exact ⟨h.size.trans (Nat.pow_le_pow_right (by decide) hm),h.first,h.second,h.det⟩

theorem preparedEntry (hn : 2^32 ≤ N) (hm : 151*precision N ≤ M) (T : Box.Store)
    (d D : ℕ) (i : Fin (N.sqrt/d)) (j : Fin (slots N d)) :
    let e := (i.val+1)*d
    planFits M (Level.prepare N T (rep N (localSize N d) j.val) (localSize N d) (e/D*D) e) := by
  dsimp only [Level.prepare]
  split
  · trivial
  · rename_i hf
    exact unrotatedEntry hn hm d D i j hf

theorem indexBuilt (hn : 2^32 ≤ N) (hm : 151*precision N ≤ M) (T : Box.Store) (d D : ℕ) :
    indexFits M (Level.index N d D T) := by
  intro i j
  by_cases hi : i < N.sqrt/d
  · by_cases hj : j < slots N d
    · simpa [Level.index,Array.getD_eq_getD_getElem?,hi,hj] using
        preparedEntry hn hm T d D ⟨i,hi⟩ ⟨j,hj⟩
    · simp [Level.index,Array.getD_eq_getD_getElem?,hi,hj,planFits]
  · simp [Level.index,Array.getD_eq_getD_getElem?,hi,planFits]

theorem indicesBuilt (hn : 2^32 ≤ N) (hm : 151*precision N ≤ M) (T : Box.Store) :
    let v := Level.precompute N T
    indexFits M v.high ∧ indexFits M v.mid ∧ indexFits M v.low :=
  ⟨indexBuilt hn hm T _ _,indexBuilt hn hm T _ _,indexBuilt hn hm T _ _⟩

theorem readerBuilt (hn : 2^32 ≤ N) (hm : 151*precision N ≤ M)
    {T : Box.Store} {V : Layers} {C : Cache}
    (ht : Online.boxCap T ≤ 2^D)
    (hv : layerFits L V.high ∧ layerFits L V.mid ∧ layerFits L V.low)
    (hc : ∀ i ≤ N.sqrt, let l := floorBlock (width N 2) i
      leafStored B n (i-l) (Level.leaf N s l C).data) :
    ReaderData L D B M n N s (Level.make N T V C) := by
  obtain ⟨ha,hb,hd⟩ := indicesBuilt hn hm T
  exact ⟨ht,⟨ha,hv.1⟩,⟨hb,hv.2.1⟩,⟨hd,hv.2.2⟩,hc⟩

end Rectangles.Analysis.Digits.Fast.RegularCount
