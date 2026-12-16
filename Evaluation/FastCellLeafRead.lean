import FastCellLeaf

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N x l r b : ℕ} {M T : Mem w}

namespace Cells.Leaf
open Line Line.Fixed Level

structure Parameters (N x : ℕ) (M : Mem w) : Prop where
  sample : M 9 = (x:Word w)
  mesh : M 48 = (denominator N:Word w)
  radius : M 49 = (Short.radius N:Word w)
  bits : M 50 = (precision N:Word w)
  width : M 51 = (Short.width N:Word w)

theorem load (h : Parameters N x M) (hb : 9 ≤ b) (hu : b < 52) (he : (M b).val = l) :
    Inputs (address b) (inputs N x l) 52 M := by
  have hh : M b = (l:Word w) := by rw [← he,castVal]
  intro i
  cases i <;> simp only [address,inputs,Int.cast_natCast]
  · exact ⟨by decide,by decide,h.sample⟩
  · exact ⟨hb,hu,hh⟩
  · exact ⟨by decide,by decide,h.mesh⟩
  · exact ⟨by decide,by decide,h.radius⟩
  · exact ⟨by decide,by decide,h.bits⟩
  · exact ⟨by decide,by decide,h.width⟩

def keyFrom (T : Mem w) : LeafKey :=
  ((decode (T 52),decode (T 53)),(decode (T 54),decode (T 55)))

def item (T : Mem w) (A : Cache) :=
  let t := two ⟨A,0⟩ (T 56).val (T 57).val #[]
  (Series.get t (T 58).val ⟨#[],#[]⟩).data

theorem read (hw : 0 < w) (h : Batch.results T 52 (values N x l)) :
    keyFrom T = Short.key N x (denominator N) l ∧
    ∀ A, item T A = (Level.leaf N x l A).data := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_⟩ := h
  constructor
  · exact Prod.ext (Prod.ext h0 h1) (Prod.ext h2 h3)
  · intro A
    have hu := uintOfDecoded hw h4
    have hv := uintOfDecoded hw h5
    have ht := uintOfDecoded hw h6
    change (T 56).val = _ at hu
    change (T 57).val = _ at hv
    change (T 58).val = _ at ht
    simp only [item,hu,hv,ht,Level.leaf]

theorem firstBase (h : SavedBoth N x l r M) :
    (M 32).val = floorBlock (Level.width N 2) r := h.first.low.bound

theorem secondBase (h : SavedBoth N x l r M) :
    (M 41).val = floorBlock (Level.width N 2) (l-1) := h.second.low.bound

end Cells.Leaf

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
