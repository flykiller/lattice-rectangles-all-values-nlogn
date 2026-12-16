import FastPanelMemory
import FastReadInputs

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Calc CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World
variable {α β : Type} {W : World α} {U : World β} {q : β → α}
variable {u v : α → Digits.Code} {f : α → VecZ} {m n h p t r' y : α → ℕ}
variable {g B H : ℕ} {a : α → Cache}

open Rectangles.Paper (Word)
open CyclicRow.Ram.Flow (Mem)
open RegularCount
open scoped Fin.CommRing

structure Ticket where
  N : ℕ
  s : ℕ
  j : ℕ
  large : 2^32 ≤ N
  sample : s < grid N
  index : j ∈ indices N.sqrt
  selected : active N s j

def image (N g : ℕ) := layout.pack (prepare N g (storedBits N g))

structure Loaded (g : ℕ) (u : Ticket) (m : ℕ) {w : ℕ} (M : Mem w) : Prop where
  room : 13 ≤ m
  size : M 9 = (u.N:Word w)
  sample : M 10 = (u.s:Word w)
  index : M 11 = (u.j:Word w)
  root : M 12 = (u.N.sqrt:Word w)
  words : ∀ i (z : ℤ), (image u.N g)[i]? = some z →
    3*u.N+2+i < m ∧ M (3*u.N+2+i) = (z:Word w)

theorem Loaded.keep {u : Ticket} {m w k : ℕ} {M T : Mem w} (hl : Loaded g u m M)
    (hk : 20 ≤ k) (e : Keeps u.N k M T) : Loaded g u m T := by
  refine ⟨hl.room,?_,?_,?_,?_,?_⟩
  · exact (e 9 le_rfl (Or.inl (by omega))).trans hl.size
  · exact (e 10 (by decide) (Or.inl (by omega))).trans hl.sample
  · exact (e 11 (by decide) (Or.inl (by omega))).trans hl.index
  · exact (e 12 (by decide) (Or.inl (by omega))).trans hl.root
  intro i z h
  have := u.large
  exact ⟨(hl.words i z h).1,(e _ (by omega) (Or.inr (by omega))).trans (hl.words i z h).2⟩

def ready (g : ℕ) : World Ticket where
  N := Ticket.N
  loaded u m M := Loaded g u m M
  keep hk h e := h.keep hk e

theorem readArg {f' : Ticket → ℕ} (hi : i < 13) (h : ∀ u, f' u ≤ grid u.N ∨ f' u ≤ 2*u.N)
    (z : ∀ u {m w : ℕ} {M : Mem w}, Loaded g u m M → M i = (f' u:Word w)) :
    Num (ready g).env f' := by
  apply Field.num (n := fun _ ↦ i) _ (Num.const _)
  refine ⟨⟨2,fun u _ ↦ TransferWidth.smallNat ?_⟩,?_⟩
  · have hm := gridFits (largeGrid u.large).prec
    change f' u ≤ 2^(2*precision u.N)
    rcases h u with h|h
    · exact h.trans hm
    · have hq : u.N+2 ≤ 2^precision u.N := Nat.le_pow_clog (by decide : 1 < 2) _
      rw [two_mul,pow_add]
      exact h.trans (Nat.mul_le_mul (by omega) (by omega))
  · intro u m w M hl
    change Loaded g u m M at hl
    exact ⟨hi.trans_le hl.room,(z u hl).trans (Int.cast_natCast _).symm⟩

end Rectangles.Analysis.Digits.Fast.Panel
