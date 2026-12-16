import FastReadBase
import FastCalcScalar

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line
variable {α β : Type}

/-- Encodes the input relation, not the execution. A legal input can
    constrain the persistent tables and up to eleven query words. -/
structure World (α : Type) where
  N : α → ℕ
  loaded : ∀ {w : ℕ}, α → ℕ → Mem w → Prop
  keep : ∀ {w m k : ℕ} {M T : Mem w} {x : α}, 20 ≤ k →
    loaded x m M → Keeps (N x) k M T → loaded x m T

namespace World
variable {W : World α} {x : α} {f g : α → ℤ}

def pull (W : World α) (p : β → α) : World β where
  N y := W.N (p y)
  loaded y := W.loaded (p y)
  keep h := W.keep h

def Narrow (W : World α) (f : α → ℤ) : Prop :=
  ∃ D, ∀ x, 2^32 ≤ W.N x → Width.Small (D*precision (W.N x)) (f x)

def Build (W : World α) (f : α → ℤ) : Prop :=
  ∀ k ≥ 20, ∃ (u : Fragment) (L C : ℕ),
    ∀ x, L ≤ W.N x → ∀ {a c w m : ℕ} {s : Bank w} {M : Mem w},
      C ≤ c → Size (W.N x) w a c → Ready m (W.N x) s M → W.loaded x m M →
      u.Works a c m (W.N x) s M
        (fun T ↦ T k = (f x : Word w) ∧ Keeps (W.N x) k M T)

structure Reads (W : World α) (f : α → ℤ) : Prop where
  narrow : W.Narrow f
  build : W.Build f

/-- All the earlier field formulas can use a certified read as an input. -/
def env (W : World α) (x : α) (i : {f : α → ℤ // W.Reads f}) := i.val x

theorem Reads.z (h : W.Reads f) : Calc.Z W.env f :=
  Calc.Z.input (E:=W.env) ⟨f,h⟩

theorem Reads.eq (h : W.Reads f) (he : ∀ x, f x = g x) : W.Reads g :=
  (funext he) ▸ h

theorem Reads.pull (h : W.Reads f) (p : β → α) : (W.pull p).Reads (fun y ↦ f (p y)) := by
  obtain ⟨⟨D,b⟩,d⟩ := h
  refine ⟨⟨D,fun y ↦ b (p y)⟩,?_⟩
  intro k hk
  obtain ⟨u,L,C,t⟩ := d k hk
  exact ⟨u,L,C,fun y ↦ t (p y)⟩

theorem narrowNat (W : World α) (n : ℕ) : W.Narrow (fun _ ↦ (n:ℤ)) := by
  refine ⟨Nat.clog 2 (n+1),?_⟩
  intro x hn
  have hp : 0 < precision (W.N x) := Nat.clog_pos (by decide) (by omega)
  have he : n+1 ≤ 2^Nat.clog 2 (n+1) := Nat.le_pow_clog (by decide) _
  exact (TransferWidth.smallNat ((Nat.le_succ n).trans he)).up (Nat.le_mul_of_pos_right _ hp)

theorem readNat (W : World α) (n : ℕ) : W.Reads (fun _ ↦ (n:ℤ)) := by
  refine ⟨W.narrowNat n,?_⟩
  intro k _
  refine ⟨script [.literal k n],k+1,0,?_⟩
  intro x hk a c w m s M _ g h _
  apply (scriptWorks g h (us := [.literal k n]) (by
    simp only [Assignment.slots,Assignment.limit]; omega)).weaken
  rintro T rfl
  change Function.update M k (n:Word w) k = _ ∧ Keeps _ _ _ (Function.update M k (n:Word w))
  rw [Function.update_self, Int.cast_natCast]
  exact ⟨rfl,Keeps.single hk (fun _ _ e ↦ Function.update_of_ne e _ _)⟩

end World
end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
