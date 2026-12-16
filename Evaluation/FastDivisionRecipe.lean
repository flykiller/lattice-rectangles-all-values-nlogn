import FastDivisionResidues

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w s t P c L k : ℕ} {D A : ℤ}

/-- Entries are indexed by the high bits of the divisor. -/
def Seeds (s : ℕ) (u : Mem w) : Prop :=
  ∀ i, 2^s ≤ i → i < 2*2^s → u i = (((2^s)^2 / i : ℕ) : Word w)

def seedIndex (d b h : Word w) : Word w := alu .shr (alu .shl d b) h

def wordSeed (u : Mem w) (d b h : Word w) :=
  (u (seedIndex d b h).val,alu .shl 1 (alu .add b h))

def wordDivide (u : Mem w) (d x b h : Word w) (k : ℕ) :=
  let p := iterations d (wordSeed u d b h) k
  finishQuotient x d p.1 (alu .shl (alu .add b h) (k:Word w))

theorem seedIndexEq (hD : 0 < D) (hB : D < 2^L) (ht : t < L) (hw : L+s ≤ w) :
    ((seedIndex (D:Word w) (s:Word w) (t:Word w)).val : ℤ) =
      Division.index (2^s) (2^t) D := by
  have hs : s < w := by omega
  have hi : (2:ℤ)^s * D < 2^w := by
    refine (mul_lt_mul_of_pos_left hB (by positivity : 0 < (2:ℤ)^s)).trans_le ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have he : alu .shl (D:Word w) (s:Word w) = (((2:ℤ)^s * D : ℤ):Word w) := by
    have hu := valNat (hs.trans Nat.lt_two_pow_self)
    rw [shiftLeft _ _ (hu.trans_lt hs),hu,radix,Int.cast_mul,Int.cast_pow,
      Nat.cast_pow,Int.cast_ofNat,Nat.cast_ofNat,mul_comm]
  rw [seedIndex,he,shift,valNat ((by omega : t < w).trans Nat.lt_two_pow_self),
    Int.natCast_ediv,valSigned (by positivity) hi,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem wordSeedEq {u : Mem w} (hu : Seeds s u)
    (hl : (2:ℤ)^t ≤ D) (hh : D < 2*2^t) (hB : D < 2^L) (ht : t < L) (hw : L+s ≤ w) :
    wordSeed u (D:Word w) (s:Word w) (t:Word w) =
      asWords w (Division.seed (2^s) (2^t) D) := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hl
  let i := (seedIndex (D:Word w) (s:Word w) (t:Word w)).val
  have he : (i:ℤ) = Division.index (2^s) (2^t) D := seedIndexEq hd hB ht hw
  obtain ⟨hl',hh'⟩ := Division.slot (by positivity : 0 < (2:ℤ)^s) (by positivity) hl hh
  rw [← he] at hl' hh'
  have hi : 2^s ≤ i := by exact_mod_cast hl'
  have hj : i < 2*2^s := by exact_mod_cast hh'
  apply Prod.ext
  · change u i = (((2^s)^2 / Division.index (2^s) (2^t) D : ℤ):Word w)
    rw [hu i hi hj,← he,← Int.cast_natCast,Int.natCast_ediv,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat]
  · change alu .shl (1:Word w) (alu .add (s:Word w) (t:Word w)) =
      (((2:ℤ)^s*2^t:ℤ):Word w)
    rw [addEq,← Nat.cast_add,power (by omega : s+t < w),← pow_add,Int.cast_pow,
      Int.cast_ofNat]

theorem iterShift (hs : 0 < s) (hw : (s+t)*2^k < w) :
    alu .shl (alu .add (s:Word w) (t:Word w)) (k:Word w) = (((s+t)*2^k:ℕ):Word w) := by
  have hk : k < w := Nat.lt_two_pow_self.trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < s+t)).trans_lt hw)
  have hv := valNat (hk.trans Nat.lt_two_pow_self)
  rw [shiftLeft _ _ (hv.trans_lt hk),hv,addEq,radix,Nat.cast_mul,Nat.cast_add]

theorem wordDivideEq {u : Mem w} (hu : Seeds (P/4) u)
    (hp : 12 ≤ P) (hk : 0 < k) (hc : 8*c ≤ 2^k)
    (hw : divisionFactor c k * P ≤ w)
    (hl : (2:ℤ)^t ≤ D) (hh : D < 2*2^t) (hD : D < 2^(c*P))
    (ha : 0 ≤ A) (hA : A < 2^(c*P)) :
    wordDivide u (D:Word w) (A:Word w) ((P/4:ℕ):Word w) (t:Word w) k =
      asWords w (A/D,A%D) := by
  have ht : t < c*P := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp (hl.trans_lt hD)
  have he := (roomForQuotient (s:=P/4) (a:=divisionFactor c k) le_rfl (by omega) ht).trans hw
  have hm := Nat.le_mul_of_pos_right (P/4+t) (show 0 < 2^k by positivity)
  have hd : D < 2^w := hD.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  have hs : 0 < P/4 := by omega
  unfold wordDivide
  rw [wordSeedEq hu hl hh hD ht (by omega),iterationsEq,
    iterShift hs (by omega : (P/4+t)*2^k < w)]
  exact (finishQuotientEq hs hk hl hh hd ha hA (by omega) he).trans
    (congrArg (asWords w) (Division.divideCorrect hp hk hc (by positivity) hl hh ha hA))


def divisionRounds (c : ℕ) := Nat.clog 2 (8*c)
def divideWidth (c : ℕ) := divisionFactor c (divisionRounds c)

theorem unsignedDivision {d x : ℕ} {u : Mem w} (hu : Seeds (P/4) u)
    (hp : 12 ≤ P) (hc : 0 < c) (hw : divideWidth c * P ≤ w)
    (hD : 0 < d) (hd : d < 2^(c*P)) (hx : x < 2^(c*P)) :
    wordDivide u (d:Word w) (x:Word w) ((P/4:ℕ):Word w)
      ((Nat.log 2 d:ℕ):Word w) (divisionRounds c) =
      (((x/d:ℕ):Word w),((x%d:ℕ):Word w)) := by
  have hk : 0 < divisionRounds c := Nat.clog_pos (by decide) (by omega)
  have he : 8*c ≤ 2^divisionRounds c := Nat.le_pow_clog (by decide) _
  have hl : (2:ℤ)^Nat.log 2 d ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hD.ne'
  have hh : (d:ℤ) < 2*2^Nat.log 2 d := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    rw [pow_succ'] at h
    exact_mod_cast h
  have h := wordDivideEq hu hp hk he hw hl hh
    (by exact_mod_cast hd) (Int.natCast_nonneg x) (by exact_mod_cast hx)
  simpa only [asWords,Int.cast_natCast,← Int.natCast_ediv,← Int.natCast_emod] using h
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
