import PaperTarget

namespace Rectangles.Paper
open Analysis
variable {w : ℕ} {p : Program} {s t : State w} {m k b : ℕ}

theorem chargeBound (hw : 0 < w) (x y z : Word w) : charge x y z ≤ 6*w := by
  have h (u : Word w) : bits u ≤ w :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr u.isLt
  have h₁ := h x
  have h₂ := h y
  have h₃ := h z
  unfold charge
  omega

theorem stepBound (hw : 0 < w) (h : step p m s = some (t,b)) : b ≤ 6*w := by
  unfold step at h
  split at h <;> (try dsimp only at h) <;> (try split at h) <;> simp only [Option.some.injEq,Prod.mk.injEq,
    reduceCtorEq] at h <;> exact h.2 ▸ chargeBound hw _ _ _

theorem runBound (hw : 0 < w) (h : Runs p m s t k b) : b ≤ 6*w*k := by
  induction h with
  | halt => omega
  | more hx _ ih =>
    rw [Nat.mul_succ]
    exact Nat.add_le_add ih (stepBound hw hx)

-- paper/main.tex, last paragraph of the proof of res:main.
-- This reduction leaves the whole WordGoal as an explicit obligation.
theorem mainOfWord (h : WordGoal) : Main := by
  obtain ⟨p,a,C,ha,h⟩ := h
  let D := 6*a*C
  have hC : C ≤ D := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨p,a,D,ha,fun N => ?_⟩
  obtain ⟨m,k,b,s,hf,hr,he,hk,hm⟩ := h N
  have hw : 0 < a * precision N :=
    Nat.mul_pos ha (Nat.clog_pos (by decide) (by omega))
  refine ⟨m,k,b,s,hf,hr,he,hk.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)),
    hm.trans (Nat.mul_le_mul_right _ hC),?_,?_⟩
  · exact ((runBound hw hr).trans (Nat.mul_le_mul_left _ hk)).trans_eq (by unfold D; ring)
  · calc
      _ ≤ C*(N+1)*(a*precision N) := Nat.mul_le_mul_right _ hm
      _ = a*C*(N+1)*precision N := by ring
      _ ≤ D*(N+1)*precision N := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        unfold D
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by decide)

end Rectangles.Paper
