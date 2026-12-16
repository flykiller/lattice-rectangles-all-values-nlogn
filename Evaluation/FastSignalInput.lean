import FastSignalFormulas

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Panel (Tracked)
variable {a b : Digits.Code} {P H g B m n t u : ℕ}

def window (N g : ℕ) (u : VecZ × VecZ) (b : Bool) :=
  limit (Single.frozen (Panel.work N g) (if b then u.2 else u.1)) (Panel.factor b N.sqrt)

def point (N g : ℕ) (A : Single.Bank) (s j : ℕ) :=
  Panel.scaledPoint N (Panel.storedBits N g) A s j

theorem windowRead {v : VecZ} (h : ‖unpack (H+2) v - x‖ ≤ stepSize H) (hx : ‖x‖ ≤ k)
    (hb : B+2 ≤ H) : Tracked B (limit (Single.frozen (H+2) v) k) x := by
  refine ⟨hx,?_⟩
  intro i hi
  simp only [limit,Single.frozen,ZTransform.shrinkEq i,
    show i+(H+2-i) = H+2 by omega]
  apply Digits.rounded
  apply h.trans
  simpa only [Nat.cast_one,one_mul] using
    Panel.scaled (k := H) (B := i) (by decide : 1 ≤ 2^0) (by omega)

theorem powerSize (N : ℕ) : N ≤ 2^precision N :=
  (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

def halfBits (P : ℕ) := (P+1)/2

theorem rootSize (N : ℕ) : N.sqrt ≤ 2^halfBits (precision N) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.sqrt_le' N).trans ((powerSize N).trans
    (Nat.pow_le_pow_right (by decide) (by unfold halfBits; omega)))

theorem capBits (hn : 2^32 ≤ N) : N/16 ≤ 2^(precision N-4) := by
  have hp := largePrecision hn
  have he := powerSize N
  conv at he => rhs; rw [show precision N = precision N-4+4 by omega,pow_add]
  omega

theorem twiceSize (N : ℕ) : 2*N ≤ 2^(precision N+1) := by
  rw [pow_succ,Nat.mul_comm 2 N]
  exact Nat.mul_le_mul_right _ (powerSize N)

theorem twiceRoot (N : ℕ) : 2*N.sqrt ≤ 2^(halfBits (precision N)+1) := by
  rw [pow_succ,Nat.mul_comm 2 _]
  exact Nat.mul_le_mul_right _ (rootSize N)

theorem windowStable (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j)
    (g : ℕ) (b : Bool) :
    Stable (precision N) (g*precision N) (if b then halfBits (precision N) else 0) 2 (window N g (Panel.solve N g s j) b)
      (Panel.value N b (safePoint N s^j)) := by
  have hp := digitsLarge hn
  have hu := (unit (N := N) (by omega) s (mem_Ico.mp hj).1).le
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he := Panel.simultaneous hn hj ha g
  refine ⟨hp,?_,?_⟩
  · change Panel.factor b N.sqrt ≤ _
    cases b
    · simp [Panel.factor]
    · exact rootSize N
  intro i hi
  apply windowRead (H := g*precision N) _ _ (by omega)
  · cases b
    · rw [Panel.undotted (by omega : 0 < N)]
      exact he.1
    · rw [Panel.dotted (by omega : 0 < N)]
      exact he.2
  · have hm := Panel.avgBound (N := N) (by omega) b
      (f := fun i ↦ (safePoint N s^j)^i) (g := fun _ ↦ 0) (e := 1)
      (fun i _ ↦ by rw [sub_zero,norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu)
    have hv : Panel.avg N b (fun _ ↦ 0) = 0 := by simp [Panel.avg]
    rw [hv,sub_zero,mul_one] at hm
    exact hm.trans (Nat.cast_le.mpr (by unfold Panel.factor; split <;> omega))

theorem pointStable (hn : 2^32 ≤ N) (hj : j ≤ 2*N) (s g : ℕ) :
    Stable (precision N) (g*precision N) 0 0
      (point N g (Panel.makeBank N (Panel.storedBits N g)) s j) (safePoint N s ^ j) := by
  refine ⟨digitsLarge hn,?_,?_⟩
  · rw [pow_zero]
    rfl
  · intro i hi
    apply Panel.atPower (by omega) hj
    unfold Panel.storedBits Panel.preload Panel.needed Panel.work
    omega

end Rectangles.Analysis.Digits.Fast.Signal
