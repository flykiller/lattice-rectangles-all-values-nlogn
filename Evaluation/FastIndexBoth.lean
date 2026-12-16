import FastIndexEnds

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N x l r : ℕ} {M : Mem w}

open Line Level Assignment
theorem leftKeepNine (M : Mem w) : execute M startLeft 9 = M 9 := rfl

attribute [local irreducible] Assignment.execute

theorem indexBothState (hn : 2^32 ≤ N) (hw : 7*precision N ≤ w) (hx : x < grid N)
    (hl : 1 ≤ l) (hu : l ≤ N.sqrt+1) (hr : r ≤ N.sqrt) (hp : IndexRequest N x l r M) :
    SavedBoth N x l r (execute M indexBoth) := by
  have hh : N.sqrt+1 < 2^w := by
    have := indexSpace hn hw
    have := Nat.sqrt_le_self N
    omega
  have hs : l-1 ≤ N.sqrt := by omega
  have ht : r < 2^w := by omega
  let A := execute M startRight
  obtain ⟨ha,er,hflag,_⟩ := rightEq hp (hu.trans_lt hh) ht
  let B := execute A (indexPrefix 30)
  obtain ⟨rb,hb,_,keepB⟩ := prefixState hn hw hx hr ha.toParametersAt er (le_refl 30)
  have eb : B 21 = (l:Word w) := (keepB 21 le_rfl (by decide)).trans ha.left
  let C := execute B startLeft
  have hc : ParametersAt N x C := by
    refine hb.agree ?_ (leftKeep B _ (by decide)) (fun i _ _ ↦ leftKeep B i (by omega))
    exact leftKeepNine B
  let T := execute C (indexPrefix 39)
  obtain ⟨rl,hd,ed,keepD⟩ :=
    prefixState hn hw hx hs hc (leftEq hl eb) (by decide : 30 ≤ 39)
  have hk (i : ℕ) (hi : 21 ≤ i) (hj : i < 39) : T i = B i :=
    (keepD i hi (Or.inl hj)).trans (leftKeep B i (by omega))
  have hf (i : ℕ) (hi : 21 ≤ i) (hj : i < 30) : T i = A i :=
    (hk i hi (by omega)).trans (keepB i hi (Or.inl hj))
  rw [indexBoth,appendExec,appendExec,appendExec]
  refine ⟨hd,rb.agree ?_,rl,?_,?_,?_⟩
  · intro i hi hj
    exact hk i (by omega) (by omega)
  · exact congrArg Fin.val ((hf 22 (by decide) (by decide)).trans ha.right) |>.trans (valNat ht)
  · exact congrArg Fin.val (ed.trans (leftEq hl eb)) |>.trans (valNat (by omega))
  · change (T 29).val = 0 ↔ l ≤ r
    rw [show T 29 = A 29 from hf 29 (by decide) (by decide)]
    exact hflag

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
