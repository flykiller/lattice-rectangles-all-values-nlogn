import FastStoreCache
import FastTableBound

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

theorem scanLength (f : VecZ → VecZ) (xs : List VecZ) (s : VecZ) :
    (Words.scanZ f xs s).length = xs.length+1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [Words.scanZ,List.length_cons,ih,List.length_cons]

structure BlockSize (N F : ℕ) (u : Box.Block) : Prop where
  ranks : u.ranks.size ≤ 2^precision N+1
  points : u.reserved.size ≤ 2^precision N
  sums : MaxPlane F (2^precision N+1) u.sums

theorem blockSize {W : Array ℕ}
    (h : Corner.Small N (Catalogue.block n q b N W z x c)) :
    BlockSize N (numFields q n) (Catalogue.block n q b N W z x c) := by
  let t := Catalogue.arrange (2^z.1) (2^z.2) c
  have hh : t.length ≤ 2^precision N := by
    have hl := h.length
    change t.toArray.size ≤ _ at hl
    simpa only [List.size_toArray] using hl
  constructor
  · simp only [Catalogue.block,List.size_toArray,(splitSpec _ _ _).1,List.length_scanl]
    exact Nat.succ_le_succ hh
  · simp only [Catalogue.block,List.size_toArray,(splitSpec _ _ _).2.1]
    exact (List.length_filter_le _ _).trans hh
  · simp only [MaxPlane,Catalogue.block,Array.size_ofFn]
    refine ⟨le_rfl,fun i hi ↦ ?_⟩
    rw [tabGet _ _ hi,List.size_toArray,scanLength]
    exact Nat.succ_le_succ hh

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
