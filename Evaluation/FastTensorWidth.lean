import FastExtraBound
import FastPoleArithmetic
import FastTensorCaps
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Machine
variable {s : Shape} {N d e A B u v i j L : ℕ}

theorem capOne : Cap 1 0 := by unfold Cap; decide
theorem capTwo : Cap 2 1 := by unfold Cap; decide
theorem capFour : Cap 4 2 := by unfold Cap; decide

theorem capDelta (hs : 0 < s.size) (hx : Cap s.size L) : Cap (delta s) (L+L) := by
  have h := boundDelta s hs
  rw [pow_two] at h
  exact Nat.le_trans ((Nat.le_add_right _ _).trans h) (hx.times hx)

theorem capGrow (hs : 0 < s.size) (hx : Cap s.size L) (h : Cap A i) :
    Cap (grow s A) (max (L+i) (L+L) + 1) :=
  (hx.times h).plus (capDelta hs hx)

theorem guardWidth (hs : 0 < s.size) (hx : Cap s.size L) (ha : Cap A (6*L)) (hb : Cap B (3*L)) :
    extra (guard s A B) ≤ 10*L+14 := by
  have ax := capGrow hs hx (ha.plus capOne)
  have bx := capGrow hs hx (hb.plus capOne)
  have ex := capGrow hs hx capOne
  have hm := (capOne.plus (ax.times ex)).plus (ex.times (bx.plus ex))
  have hg := ((capGrow hs hx hm).plus capOne).extraBound
  unfold guard mixError
  exact hg.trans (by omega)

theorem dataBounds (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ divisors d) (ord w : Bool) :
    let L := precision N + 3
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let a := fun i : U e => atKey r (d/e * (i⁻¹ : U e).val.val)
    let c := fun i : U e => Machine.kernel (coeffs N ord w) i
    Cap e L ∧ Cap (total a) (6*L) ∧ Cap (total c) (3*L) := by
  intro L r a c
  have hp := (mem_filter.mp he).2
  have hpos : 0 < e := by omega
  have hb : e < 4*N.sqrt :=
    lt_of_le_of_lt (Nat.le_of_dvd (mem_Ico.mp hd).1 (Nat.mem_divisors.mp (mem_filter.mp he).1).1)
      (mem_Ico.mp hd).2
  have hr : 8*N.sqrt ≤ 2^L := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (N+2)
    change N+2 ≤ 2^precision N at this
    unfold L
    rw [pow_add]
    have := Nat.sqrt_le_self N
    omega
  have hh : e ≤ 2^L := by omega
  refine ⟨hh,?_,?_⟩
  · have h (u : U e) : (a u).bound ≤ (2^L)^5 :=
      rowCap (by omega : 4*N.sqrt ≤ 2^L) (by omega) hd ord w _
        (mem_Ico.mp (liftFacts he u⁻¹).1).2
    refine (totalBound hpos a _ h).trans ((Nat.mul_le_mul_right _ hh).trans_eq ?_)
    rw [← pow_succ',← pow_mul,mul_comm L]
  · have h (u : U e) : (c u).bound ≤ (2^L)^2 := kernelCap hp hb hr ord w u
    refine (totalBound hpos c _ h).trans ((Nat.mul_le_mul_right _ hh).trans_eq ?_)
    rw [← pow_succ',← pow_mul,mul_comm L]

def batchBits (N : ℕ) := Memo.floorBits N + 26*precision N + 124

theorem columnWidth (hn : 2 ≤ N) (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ divisors d)
    (ord w : Bool) (hp : 0 < e) :
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let a := fun i : U e => atKey r (d/e * (i⁻¹ : U e).val.val)
    let c := fun i : U e => Machine.kernel (coeffs N ord w) i
    batchBits N + extra (guard (Mixed.radix hp).shape (total a) (total c)) ≤
      196*precision N+754 := by
  intro r a c
  obtain ⟨hx,ha,hc⟩ := dataBounds hd he ord w
  have eq := Mixed.sizeEq hp (Mixed.radix hp)
  have hs : 0 < (Mixed.radix hp).shape.size := by rw [eq]; exact Nat.totient_pos.mpr hp
  have hl : Cap (Mixed.radix hp).shape.size (precision N+3) := by
    rw [eq]
    exact Nat.le_trans (Nat.totient_le _) hx
  have hg := guardWidth hs hl (A:=total a) (B:=total c) ha hc
  have hh := Memo.levelWidth hn (B:=Memo.floorBits N) (by unfold Memo.count; omega)
  unfold batchBits
  omega

end Rectangles.Analysis.Digits.Fast.Tensor
