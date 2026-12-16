import FastCalcExecute

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open RegularCount
namespace Pack
variable {N s l r : α → ℕ} {addr : ι → ℕ} {i D W a c m n : ℕ}

def budget (a k : ℕ) := 102 + 612*a + k + 6*a*k

theorem setupBound (n a : ℕ) {j b : ℕ} (k : ℕ)
    (hj : j ≤ 5*precision n + 60*n + 37) (hb : b ≤ 6*(a*precision n)*j) :
    j ≤ budget a k*(n+1)*precision n ∧ b ≤ budget a k*(n+1)*precision n^2 ∧
    divisionSpace n + 9 ≤ budget a k*(n+1) ∧
    (divisionSpace n+9)*(a*precision n) ≤ budget a k*(n+1)*precision n := by
  have hp : 0 < precision n := Nat.clog_pos (by decide) (by omega)
  have he : n ≤ n*precision n := Nat.le_mul_of_pos_right _ hp
  have h : j ≤ 102*(n+1)*precision n := by
    rw [mul_assoc,Nat.add_mul,one_mul]; omega
  have ht : divisionSpace n+9 ≤ 11*(n+1) := by unfold divisionSpace; omega
  unfold budget
  refine ⟨h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))),?_,
    ht.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
  · calc
      _ ≤ 6*(a*precision n)*(102*(n+1)*precision n) := hb.trans (Nat.mul_le_mul_left _ h)
      _ = 612*a*(n+1)*precision n^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · calc
      _ ≤ 11*(n+1)*(a*precision n) := Nat.mul_le_mul_right _ ht
      _ = 11*a*(n+1)*precision n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem queryBound (n a k : ℕ) {j b : ℕ} (hj : j ≤ k) (hb : b ≤ 6*(a*precision n)*j) :
    j ≤ budget a k ∧ b ≤ budget a k*precision n := by
  unfold budget
  refine ⟨by omega,?_⟩
  calc
    _ ≤ 6*(a*precision n)*k := hb.trans (Nat.mul_le_mul_left _ hj)
    _ = 6*a*k*precision n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def Setup (p : Pack E N s l r addr i D) (a c n : ℕ) :=
  let w := a*precision n
  let m := divisionSpace n
  let C := budget a (p.ticks a c)
  Fits prepareArithmetic.program n w m ∧
  ∃ (st : State w) (j b : ℕ), Runs prepareArithmetic.program m (init w n) st j b ∧
    j ≤ C*(n+1)*precision n ∧ b ≤ C*(n+1)*precision n^2 ∧ m+9 ≤ C*(n+1) ∧
    (m+9)*w ≤ C*(n+1)*precision n ∧ (∀ z < n, st.mem z = wrap w 0) ∧
    Ready m n st.reg st.mem ∧
    ∀ T : Mem w, (∀ z ≥ n, T z = st.mem z) → Ready m n st.reg T

theorem Checked.setup {p : Pack E N s l r addr i D} (h : p.Checked a c n) :
    p.Setup a c n := by
  have g := h.2.2
  obtain ⟨hf,_,st,j,b,hj,hk,hb,_,hz,ht,hu⟩ :=
    IndexSet.setup g.size.large (le_trans (by decide : 2 ≤ 7) g.lower) g.size.width
  obtain ⟨h₁,h₂,h₃,h₄⟩ := setupBound n a (p.ticks a c) hk hb
  exact ⟨hf,st,j,b,hj,h₁,h₂,h₃,h₄,hz,ht,hu⟩

end Pack

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
