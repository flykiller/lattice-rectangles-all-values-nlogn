import FastIndexLevel

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N d D e x i k : ℕ} {M : Mem w}

open Line Line.Fixed Level Transfer Safe Assignment

namespace Assignment

theorem appendExec (M : Mem w) (xs ys : List Assignment) :
    execute M (xs ++ ys) = execute (execute M xs) ys := by
  induction xs generalizing M with
  | nil => rfl
  | cons u us ih => exact ih _

def copyAt (i k : ℕ) : Assignment := .binary i i k (.op .band)

theorem copyEq (M : Mem w) (i k : ℕ) :
    (copyAt i k).act M = Function.update M k (M i) := by
  change Function.update M k (alu .band (M i) (M i)) = _
  rw [selfAnd]

end Assignment

/-- Each result occupies three cells. The third is the block boundary
    used in the lookup of the remaining leaf. -/
def saveIndex (k : ℕ) : List Assignment :=
  [copyAt 18 k,copyAt 20 (k+1),copyAt 17 (k+2)]

theorem saveEq (M : Mem w) (hk : 21 ≤ k) :
    execute M (saveIndex k) =
      Function.update (Function.update (Function.update M k (M 18)) (k+1) (M 20))
        (k+2) (M 17) := by
  simp only [saveIndex,Assignment.execute,copyEq,Function.update_of_ne (by omega : 20 ≠ k),
    Function.update_of_ne (by omega : 17 ≠ k+1),Function.update_of_ne (by omega : 17 ≠ k)]

theorem saveUnchanged (M : Mem w) (hk : 21 ≤ k) (hi : i < k ∨ k+2 < i) :
    execute M (saveIndex k) i = M i := by
  rw [saveEq M hk,Function.update_of_ne (by omega : i ≠ k+2),
    Function.update_of_ne (by omega : i ≠ k+1),Function.update_of_ne (by omega : i ≠ k)]

def readSaved (N x d k : ℕ) (M : Mem w) (V : Box.Store) (H : Index) (T : BankZ) :
    Option Level.Part :=
  if (M k).val = 0 then none
  else
    let z := entryAt N d H T (M (k+1)).val
    some ⟨z.2,(Level.gather N V x (denominator N) z.1).data⟩

structure SavedIndex (N x d D e k : ℕ) (M : Mem w) : Prop where
  bound : (M (k+2)).val = floorBlock d e
  entry : ∀ V H T, readSaved N x d k M V H T =
    (Level.access N V H T x d D (floorBlock d e)).data

theorem SavedIndex.agree {T : Mem w} (h : SavedIndex N x d D e k M)
    (ht : ∀ i, k ≤ i → i ≤ k+2 → T i = M i) : SavedIndex N x d D e k T := by
  constructor
  · rw [ht _ (by omega) le_rfl,h.bound]
  · intro V H A
    rw [← h.entry V H A]
    simp only [readSaved,ht k le_rfl (by omega),ht (k+1) (by omega) (by omega)]

theorem saveResult (h : IndexResult N x d D e M) (hn : 2^32 ≤ N)
    (hw : 7*precision N ≤ w) (hx : x < grid N) (hd : (balanced N).leaf ≤ d)
    (he : e ≤ N.sqrt) (hk : 21 ≤ k) :
    SavedIndex N x d D e k (execute M (saveIndex k)) := by
  have hf : floorBlock d e < 2^w :=
    ((floorLe d e).trans (he.trans (Nat.sqrt_le_self N))).trans_lt
      ((Nat.le_mul_of_pos_left N (by decide : 0 < 131072)).trans_lt (indexSpace hn hw))
  constructor
  · rw [saveEq M hk,Function.update_self,h.block,valNat hf]
  · intro V H T
    rw [← h.access hn hw hx hd he V H T,saveEq M hk]
    simp only [readSaved,readEntry,Function.update_self,
      Function.update_of_ne (by omega : k ≠ k+2),
      Function.update_of_ne (by omega : k+1 ≠ k+2),
      Function.update_of_ne (by omega : k ≠ k+1)]

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
