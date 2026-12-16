import Parameters
import FastRegQuery

namespace Rectangles.Analysis.Digits.Fast.Online
open Line Level

def angleCap (N : ℕ) := grid N + denominator N + 2*(grid N+1)*(16*N.sqrt*(2*N.sqrt))+1
def tagCap (N : ℕ) := 2*(angleCap N*N.sqrt)+angleCap N
def GoodRow (N : ℕ) (z : Row) : Prop :=
  z.start ≤ N.sqrt ∧ z.step ≤ N.sqrt ∧ z.last ≤ N.sqrt ∧
  z.base.natAbs ≤ tagCap N ∧ z.delta.natAbs ≤ tagCap N + tagCap N

end Rectangles.Analysis.Digits.Fast.Online

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level Online
variable {L N s n : ℕ} {r : Row}

private theorem capPlus {a b d e : ℕ} (ha : a ≤ 2^d) (hb : b ≤ 2^e) :
    a + b ≤ 2^(max d e+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add (ha.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    (hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

private theorem capTimes {a b d e : ℕ} (ha : a ≤ 2^d) (hb : b ≤ 2^e) :
    a * b ≤ 2^(d+e) := by rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem gridFits (h : precision N + 1 ≤ L) : grid N ≤ 2^L := by
  have hc : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have hu : (3*N+1)/2+1 ≤ 2^(precision N+1) := by rw [pow_succ]; omega
  exact Nat.pow_le_pow_right (by decide)
    (((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hu).trans h)

theorem sqrtFits (h : precision N ≤ L) : N.sqrt ≤ 2^L := by
  have hc : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  exact (Nat.sqrt_le_self N).trans ((show N ≤ 2^precision N by omega).trans
    (Nat.pow_le_pow_right (by decide) h))

theorem tagFits (hl : 16 ≤ L) (hp : precision N + 1 ≤ L) :
    tagCap N + tagCap N ≤ 2^(6*L) := by
  have hg := gridFits hp
  have hd : denominator N ≤ 2^L := hg
  have hk := sqrtFits (N:=N) (show precision N ≤ L by omega)
  have ho : 1 ≤ 2^0 := by decide
  have ht : 2 ≤ 2^1 := by decide
  have hs : 16 ≤ 2^4 := by decide
  have ha := capPlus (capPlus (capPlus hg hd) (capTimes (capTimes ht (capPlus hg ho))
    (capTimes (capTimes hs hk) (capTimes ht hk)))) ho
  have hh := capPlus (capTimes ht (capTimes ha hk)) ha
  exact (capPlus hh hh).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Rectangles.Analysis.Digits.Fast.RegularCount
