import LocalArray
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s d b : ℕ}

theorem dividesLocal {e : ℕ} (he : d = 2^e) : d ∣ localScale N d := by
  unfold localScale
  rcases le_total (baseScale N) d with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h]
  have hu : baseScale N = 2^(9+(precision N+9)/10*2) := by
    rw [pow_add,pow_mul]; rfl
  rw [he,hu] at h ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)

theorem noPoints (N s : ℕ) (w p : Bool) (ds : List ℕ) :
    onlyFar N s w p ds ∅ = 0 := by
  induction ds with
  | nil => rfl
  | cons i ds ih => simp [onlyFar,kept,farSet,valuePart,polyPart,ih]

def nearResult (N s m l r : ℕ) (w p : Bool) :=
  if flatTile N s m l r then flatRead N s m l r w p
  else catalogueRead N s (orientZ N s (tileChart N s m l r)) w p

def cachedBlock (N s d : ℕ) (left : ℕ → ℕ) (w p : Bool)
    (bank : Array (Array Stack)) (b : ℕ) :=
  stackEval N s (if b = 0 then [] else bankReadZ N d bank s b) +
    nearResult N s (localScale N d) (left b) b w p

theorem cachedBlockEq (hn : 2 ≤ N) (hs : s < grid N) (hd : 0 < d)
    (left : ℕ → ℕ) (w p : Bool) (ds : List ℕ)
    (hdiv : ∀ i ∈ ds, i ∣ localScale N d)
    (hk : b ≤ N.sqrt) (ha : d ∣ b)
    (hp : pickScale N (ds.getLast?.getD 0) (left b) b = localScale N d) :
    cachedBlock N s d left w p (buildRows N d left w p ds) b =
      terminalRead N s w p ds (left b) b := by
  let m := localScale N d
  let T := buildRows N d left w p ds
  have he : stackEval N s (if b = 0 then [] else bankReadZ N d T s b) =
      onlyFar N s w p (ds ++ [m]) (outside N s m (left b) b) := by
    split
    · rename_i h; subst b
      have hz : Ioc (left 0) 0 = ∅ := by ext i; simp
      rw [outside,hz,empty_sdiff,noPoints]; rfl
    · rename_i h
      unfold T
      rw [bankReadZExact hn hs hd left w p ds hdiv (Nat.pos_of_ne_zero h) hk ha,farData,stackSpec]
  unfold cachedBlock terminalRead
  dsimp only
  rw [he,hp]
  unfold outside nearResult
  by_cases hf : flatTile N s m (left b) b
  · simp only [m] at hf ⊢
    rw [ite_eq_left hf,ite_eq_left hf,ite_eq_left hf]; rfl
  · simp only [m] at hf ⊢
    rw [ite_eq_right hf,ite_eq_right hf,ite_eq_right hf]; rfl

end Rectangles.Analysis.Line
