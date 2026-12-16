import FastDivisionRestore

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m m' a b k : ℕ} 

theorem Run.extend {u : Code} {s t : Bank w} {M T : Mem w}
    (h : Run m u s M t T k) (hm : m ≤ m') : Run m' u s M t T k := by
  induction h with
  | cpu h => exact .cpu h
  | read s M d i h => exact .read s M d i (h.trans_le hm)
  | write s M i r h => exact .write s M i r (h.trans_le hm)
  | seq _ _ ih ig => exact .seq ih ig
  | skip he => exact .skip he
  | take he _ ih => exact .take he ih
  | stop he => exact .stop he
  | more he _ _ ih ig => exact .more he ih ig

theorem Saved.extend {M T : Mem w} (ht : Saved m N b M) (hm : m ≤ m') (hw : m' ≤ 2^w)
    (hu : ∀ i < m, T i = M i) : Saved m' N b T := by
  have hr := ht.table.room
  refine ⟨⟨hw,hr.trans hm,?_⟩,?_,?_⟩
  · intro i hi j hj
    have := indexLt hi hj
    rw [hu _ (by omega),ht.table.read i hi j hj]
  · rw [hu _ (by omega),ht.shift]
  · rw [hu _ (by omega),ht.mask]

def divisionSpace (N : ℕ) := 3*N+2

theorem divisionRoom (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N) :
    tableSpace N + 2*radix (digitBits N) ≤ divisionSpace N ∧ divisionSpace N < 2^w := by
  have hh := sizes hn (by omega : 0 < a)
  have hb : 2 ≤ radix (digitBits N) := Nat.succ_le_of_lt (one_lt_pow₀ (by decide) hh.1.ne')
  have hx := (Nat.mul_le_mul_right _ hb).trans hh.2.2.1
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (N+2)
  change N+2 ≤ 2^precision N at hp
  have ht : 2 < precision N := by
    by_contra! h
    have := hp.trans (Nat.pow_le_pow_right (by decide) h)
    omega
  have hg : precision N + 2 ≤ w := by rw [he]; nlinarith
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  rw [pow_add] at hw
  unfold divisionSpace tableSpace
  omega

theorem extraCost (hb : radix b*radix b ≤ N) :
    extraTicks b ≤ 42*N+15 := by
  have hi : b < radix b := Nat.lt_two_pow_self
  have hh := (Nat.mul_le_mul_left (radix b) hi.le).trans hb
  have ht : radix b ≤ N :=
    (Nat.le_mul_of_pos_right _ (show 0 < radix b by unfold radix; positivity)).trans hb
  unfold extraTicks
  have he : radix b * (5*b+4+8) = 5*(radix b*b)+12*radix b := by ring
  have hr : radix b * (9*radix b+8+8) = 9*(radix b*radix b)+16*radix b := by ring
  rw [he,hr]
  omega

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
