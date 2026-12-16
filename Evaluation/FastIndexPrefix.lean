import FastIndexParams

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N e x k : ℕ} {M T : Mem w}

open Line Level Assignment

def indexPrefix (k : ℕ) :=
  lowerPass 2 k ++ lowerPass 3 (k+3) ++ upperPass (k+6)

structure SavedPrefix (N x e k : ℕ) (M : Mem w) : Prop where
  low : SavedIndex N x (Level.width N 2) (Level.width N 3) e k M
  mid : SavedIndex N x (Level.width N 3) (Level.width N 4) e (k+3) M
  high : SavedIndex N x (Level.width N 4) 0 e (k+6) M

theorem SavedPrefix.agree (h : SavedPrefix N x e k M)
    (ht : ∀ i, k ≤ i → i ≤ k+8 → T i = M i) : SavedPrefix N x e k T :=
  ⟨h.low.agree (fun i _ _ ↦ ht i (by omega) (by omega)),
   h.mid.agree (fun i _ _ ↦ ht i (by omega) (by omega)),
   h.high.agree (fun i _ _ ↦ ht i (by omega) (by omega))⟩

attribute [local irreducible] Assignment.execute

theorem prefixState (hn : 2^32 ≤ N) (hw : 7*precision N ≤ w) (hx : x < grid N)
    (he : e ≤ N.sqrt) (hp : ParametersAt N x M) (h10 : M 10 = (e:Word w)) (hk : 30 ≤ k) :
    let T := execute M (indexPrefix k)
    SavedPrefix N x e k T ∧ ParametersAt N x T ∧ T 10 = M 10 ∧
      ∀ i ≥ 21, i < k ∨ k+8 < i → T i = M i := by
  let A := execute M (lowerPass 2 k)
  let B := execute A (lowerPass 3 (k+3))
  let C := execute B (upperPass (k+6))
  have ka : Keep k M A := passKeep M (by decide : 14 ≤ 24) (by decide : 14 ≤ 26) hk 23
  have kb : Keep (k+3) A B :=
    passKeep A (by decide : 14 ≤ 25) (by decide : 14 ≤ 27) (by omega) 24
  have kc : Keep (k+6) B C :=
    passKeep B le_rfl (by decide : 14 ≤ 28) (by omega) 25
  have ha := ka.params hk hp
  have hb := kb.params (by omega) ha
  have hc := kc.params (by omega) hb
  have ea := ka.2.1.trans h10
  have eb := kb.2.1.trans ea
  have hl := lowerResult hn hw hx he hp h10 hk (le_refl 2) (by decide)
  have hm := lowerResult hn hw hx he ha ea (by omega : 30 ≤ k+3) (by decide : 2 ≤ 3) le_rfl
  have hh := upperResult hn hw hx he hb eb (by omega : 30 ≤ k+6)
  rw [indexPrefix,appendExec,appendExec]
  refine ⟨⟨hl.agree ?_,hm.agree ?_,hh⟩,hc,kc.2.1.trans (kb.2.1.trans ka.2.1),?_⟩
  · intro i hi hj
    exact (kc.2.2.2 i (by omega) (by omega)).trans (kb.2.2.2 i (by omega) (by omega))
  · intro i hi hj
    exact kc.2.2.2 i (by omega) (by omega)
  · intro i hi hj
    exact (kc.2.2.2 i hi (by omega)).trans
      ((kb.2.2.2 i hi (by omega)).trans (ka.2.2.2 i hi (by omega)))

def savedPieces (N x k : ℕ) (M : Mem w) (P : PreparedZ) : Pieces :=
  ⟨readSaved N x (Level.width N 4) (k+6) M P.boxes P.plans.high P.layers.high,
   readSaved N x (Level.width N 3) (k+3) M P.boxes P.plans.mid P.layers.mid,
   readSaved N x (Level.width N 2) k M P.boxes P.plans.low P.layers.low,
   (Level.leaf N x (M (k+2)).val P.tails).data⟩

theorem SavedPrefix.matches (h : SavedPrefix N x e k M) (P : PreparedZ) :
    (if e = 0 then none else some (savedPieces N x k M P)) = (Level.readPrefix N x P e).data := by
  by_cases he : e = 0
  · rw [ite_eq_left he,Level.readPrefix,ite_eq_left he]
  · rw [ite_eq_right he,Level.readPrefix,ite_eq_right he]
    simp only [savedPieces,h.low.entry,h.mid.entry,h.high.entry,h.low.bound]

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
