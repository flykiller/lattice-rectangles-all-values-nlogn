import FastStoreBlockSize

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec Cells.Calc
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt
open Line.Build
attribute [local irreducible] Words.boxBits Words.boxSigned
  Catalogue.weights Catalogue.arrange Direction.store Direction.table LeafPath.computedTree
  WidthProof.factor
variable {z : Build.Shape} {x : Build.Key} {c : OrderCode} {a b n q : ℕ} {u : Box.Block}

noncomputable def blockCost (N : ℕ) :=
  let v := 2^precision N
  let ranks := Enclosed.cost (v+1) (v+1)
  let held := Enclosed.cost v (v+2)
  let row := Enclosed.cost (v+1) (2^(WidthProof.factor*precision N)+2)
  ranks+(held+Enclosed.cost (numFields Build.Q Build.D) row+1)+1

theorem blockWidth : LogWidth blockCost := by
  have v := Linear.bit.power
  have e := v.add (LogWidth.fixed 1)
  have f := (Linear.bit.mul WidthProof.factor).power
  have ht := cost v (v.add (LogWidth.fixed 2))
  have hs := cost (LogWidth.fixed (numFields Build.Q Build.D)) (cost e (f.add (LogWidth.fixed 2)))
  exact ((cost e e).add ((ht.add hs).add (LogWidth.fixed 1))).add (LogWidth.fixed 1)

theorem blockWords (hn : 2^32 ≤ N) (hs : BlockSize N (numFields Build.Q Build.D) u)
    (ht : Corner.Small N u) (hf : storedBlock (Words.boxSigned N) u) :
    Enclosed (blockCost N) (Codec.block.pack u) := by
  have hr := Enclosed.arrayD (d := Codec.unsigned) (a := u.ranks) 0
    (fun i _ ↦ scalarNat (ht.ranks i)) hs.ranks
  have hp := Enclosed.arrayD (d := Codec.vec) (a := u.reserved) (0,0)
    (fun i _ ↦ vecWord (ht.points i)) hs.points
  have hv : Enclosed (Enclosed.cost (numFields Build.Q Build.D)
      (Enclosed.cost (2^precision N+1) (2^(WidthProof.factor*precision N)+2)))
      ((Codec.vec.plane 0).pack u.sums) := by
    apply planeBound 0 hs.sums
    intro i hi j hj
    have hm : (u.sums.getD i #[]).getD j 0 ∈ u.sums.getD i #[] := by
      generalize u.sums.getD i #[] = xs at hj ⊢
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hj,
        Option.getD_some]
      exact Array.getElem_mem hj
    exact vecWord (Width.vector (hf i hi _ hm) (WidthProof.sizes hn).box)
  exact hr.joined (hp.joined hv)

theorem block (hn : 2^32 ≤ N) (hz : z ∈ shapeCodes N) (hk : x ∈ keysZ N globalCap)
    (hc : c ∈ orderCodes (2^z.1) (2^z.2)) :
    Enclosed (blockCost N) (Codec.block.pack
      (Catalogue.block Build.D Build.Q (Words.boxBits N) N
        (Catalogue.weights Build.D Build.Q) z x c)) := by
  have h := Corner.computed hn z (Finset.mem_filter.mp hz).2
    Build.D Build.Q (Words.boxBits N) (Catalogue.weights Build.D Build.Q) x c
  exact blockWords hn (blockSize h) h (computedBlock hz hk hc)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
