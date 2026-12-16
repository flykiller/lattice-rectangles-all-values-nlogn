import FastScriptPlace

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
variable {d : ℕ}

def transferWords : ℕ → ℕ → ℕ → Fragment
  | 0,_,_ => script []
  | d+1,i,j => (moveWord i j).seq (transferWords d (i+1) (j+1))

theorem transferSpec (g : Size N w a c) (h : Ready m N s M)
    (hi : i+d ≤ N) (hj : j+d ≤ i) :
    (transferWords d i j).Works a c m N s M (fun T ↦
      (∀ k < d, T (j+k) = M (i+k)) ∧ ∀ k, k < j ∨ j+d ≤ k → T k = M k) := by
  induction d generalizing i j s M with
  | zero =>
    apply (scriptWorks g h (us := []) (Nat.zero_le _)).weaken
    rintro T rfl
    exact ⟨fun k hk ↦ (Nat.not_lt_zero k hk).elim,fun _ _ ↦ rfl⟩
  | succ d ih =>
    apply (moveWordSpec (i := i) (j := j) g h (by omega) (by omega)).seq
    rintro t T ht ⟨he,hk⟩
    apply (ih (i := i+1) (j := j+1) ht (by omega) (by omega)).weaken
    rintro R ⟨ha,hb⟩
    constructor
    · rintro (_|k) h₁
      · rw [Nat.add_zero,Nat.add_zero,hb j (by omega),he]
      · rw [show j+k.succ = j+1+k by omega,ha k (by omega),
          hk _ (by omega),show i+1+k = i+k.succ by omega]
    · intro k h₁
      rw [hb k (by omega),hk k (by omega)]

def commit (i : ℕ) := transferWords 20 i 0

theorem commitSpec (g : Size N w a c) (h : Ready m N s M)
    (hi : i+20 ≤ N) (hj : 20 ≤ i) :
    (commit i).Works a c m N s M (fun T ↦
      (∀ k < 20, T k = M (i+k)) ∧ ∀ k ≥ 20, T k = M k) := by
  apply (transferSpec (i := i) (j := 0) (d := 20) g h hi (by omega)).weaken
  rintro T ⟨he,hk⟩
  exact ⟨fun k h₁ ↦ by simpa only [Nat.zero_add] using he k h₁,fun k h₁ ↦ hk k (by omega)⟩

end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
