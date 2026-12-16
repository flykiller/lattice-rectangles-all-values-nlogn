import FastWholeCube

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Whole
open Service.Choose
variable {r t : Bank w} {b D E : ℕ} {u : Fragment} {v : Code}

variable {B : ℕ}

theorem Room.threshold (h : Room u c L B a) (N : ℕ) : L < 2^(a*precision N) := by
  have hh := h.whole N
  rw [length] at hh
  omega

theorem Room.short (h : Room u c L B a) (N : ℕ) :
    (Short.code L).len < 2^(a*precision N) := by
  have hh := h.whole N
  rw [length] at hh
  omega

theorem Room.high (h : Room u c L B a) (N : ℕ) :
    (Reap.machine u a c).len < 2^(a*precision N) := by
  have hh := h.whole N
  rw [length] at hh
  rw [Reap.machine,Code.len]
  omega

theorem Room.input (h : Room u c L B a) (N : ℕ) : N < 2^(a*precision N) := by
  have hh : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
  exact lt_of_lt_of_le (by omega : N < 2^precision N)
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ h.positive))

theorem Room.widthPos (h : Room u c L B a) (N : ℕ) : 0 < a*precision N :=
  Nat.mul_pos h.positive (precisionPos N)

theorem bounds (h : 0 < L) :
    L-1 < L ∧ ¬ L < L ∧ (∀ N, N < L ∨ L ≤ N) :=
  ⟨by omega,lt_irrefl _,fun _ ↦ by omega⟩

def Residue (L a N : ℕ) :=
  let w := a*precision N
  ∀ (s : Bank w) (M : Mem w), (s 0).val = N →
    ∃ t T b, Run (N+1) (Short.code L) s M t T b ∧
      b ≤ (Short.code L).len ∧ Reap.Exit.correct N T

theorem Room.small (h : Room u c L B a) (hn : N < L) : Residue L a N := by
  intro s M hs
  exact Short.run (h.widthPos N) hs hn (h.threshold N) (h.short N) M

theorem Room.boundaries (h : Room u c L B a) (hl : 0 < L) :
    Residue L a 0 ∧ Residue L a (L-1) ∧ ¬ L < L :=
  ⟨h.small hl,h.small (bounds hl).1,(bounds hl).2.1⟩

theorem verified {B : ℕ} (h : Reap.Large u c K L B) :
    ∃ a, Room u c L B a ∧ (∀ N, N < L → Residue L a N) ∧
      (∀ N, L ≤ N → Reap.executes (Reap.machine u a c) (Reap.time u a c) N (a*precision N)) ∧
      Residue L a 0 ∧ Residue L a (L-1) ∧ ¬ L < L := by
  obtain ⟨a,hr⟩ := choose u c L B
  exact ⟨a,hr,fun _ hn ↦ hr.small hn,h.run _ hr.width,hr.boundaries
    (by have := h.threshold;omega)⟩
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
