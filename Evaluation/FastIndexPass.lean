import FastIndexStore

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N D e x i j k z u v : ℕ} {M : Mem w}

open Line Line.Fixed Level Transfer Safe Assignment

/-- Fixed cells 9, 10 and 14 retain the coordinate, the endpoint and
    the grid shift while the level-specific parameters change. -/
def loadLayer (i j z : ℕ) : List Assignment :=
  [copyAt i 11,copyAt j 12,copyAt z 13]

theorem loadLayerEq (M : Mem w) (hj : 14 ≤ j) (hz : 14 ≤ z) (i : ℕ) :
    execute M (loadLayer i j z) =
      Function.update (Function.update (Function.update M 11 (M i)) 12 (M j)) 13 (M z) := by
  simp only [loadLayer,Assignment.execute,copyEq,Function.update_of_ne (by omega : j ≠ 11),
    Function.update_of_ne (by omega : z ≠ 11),Function.update_of_ne (by omega : z ≠ 12)]

def pass (i j z k : ℕ) := loadLayer i j z ++ indexScript ++ saveIndex k

def Keep (k : ℕ) (M T : Mem w) : Prop :=
  T 9 = M 9 ∧ T 10 = M 10 ∧ T 14 = M 14 ∧
  ∀ t ≥ 21, t < k ∨ k+2 < t → T t = M t

theorem passKeep (M : Mem w) (hj : 14 ≤ j) (hz : 14 ≤ z) (hk : 30 ≤ k) (i : ℕ) :
    Keep k M (execute M (pass i j z k)) := by
  rw [pass,appendExec,appendExec]
  have hk' : 21 ≤ k := by omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [saveUnchanged _ hk' (by omega : 9 < k ∨ k+2 < 9)]
    rfl
  · rw [saveUnchanged _ hk' (by omega : 10 < k ∨ k+2 < 10)]
    rfl
  · rw [saveUnchanged _ hk' (by omega : 14 < k ∨ k+2 < 14)]
    rfl
  · intro t ht ht'
    rw [saveUnchanged _ hk' ht',
      preserved ((by decide : Assignment.slots indexScript ≤ 21).trans ht),loadLayerEq _ hj hz]
    rw [Function.update_of_ne (by omega : t ≠ 13),Function.update_of_ne (by omega : t ≠ 12),
      Function.update_of_ne (by omega : t ≠ 11)]

theorem passSpec (hn : 2^32 ≤ N) (hw : 7*precision N ≤ w) (hx : x < grid N)
    (he : e ≤ N.sqrt) (hd : (balanced N).leaf ≤ 2^u) (hd' : 2^u ≤ N.sqrt)
    (hu : u < w) (hv : v < w) (hj : 14 ≤ j) (hz : 14 ≤ z) (hk : 30 ≤ k)
    (h9 : M 9 = (x:Word w)) (h10 : M 10 = (e:Word w)) (h14 : M 14 = (gridShift N:Word w))
    (hi : M i = (u:Word w)) (hj' : M j = (v:Word w))
    (hz' : M z = (Level.slots N (2^u):Word w))
    (ha : enabled (2^u) (2^v) e ↔ enabled (2^u) D e) :
    SavedIndex N x (2^u) D e k (execute M (pass i j z k)) := by
  let A := execute M (loadLayer i j z)
  have hl : RowInput e u v A := by
    unfold A
    rw [loadLayerEq _ hj hz]
    exact ⟨h10,hi,hj'⟩
  have hc : ColumnInput N x (2^u) A := by
    unfold A
    rw [loadLayerEq _ hj hz]
    exact ⟨h9,hz',h14⟩
  obtain ⟨hr,hg,hp⟩ := indexRoom hn hx hd' hw
  have hm := indexState hl hc (he.trans_lt hr) hu hv hp hg
  have ht : IndexResult N x (2^u) D e (execute A indexScript) :=
    ⟨⟨hm.zero,hm.row,hm.block,hm.skip.trans (not_congr ha)⟩,hm.column,hm.offset⟩
  rw [pass,appendExec,appendExec]
  exact saveResult ht hn hw hx hd he (by omega)

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
