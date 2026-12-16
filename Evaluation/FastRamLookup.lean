import FastRamPieces

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off : ℕ} {x y z : Word w} {s : Bank w} {M : Mem w}

structure DigitTable (m b off : ℕ) (M : Mem w) : Prop where
  fits : m ≤ 2^w
  room : off + radix b * radix b ≤ m
  read : ∀ i < radix b, ∀ j < radix b, M (off + (i*radix b+j)) = ((i*j:ℕ) : Word w)

-- The operands and running sum occupy registers 0,1,2. Registers 3 and 4 are scratch.
structure ProductState (b off : ℕ) (x y z : Word w) (s : Bank w) : Prop where
  width : b < w
  first : s 0 = x
  second : s 1 = y
  acc : s 2 = z
  mask : (s 5).val = radix b - 1
  shift : (s 6).val = b
  base : (s 7).val = off

def address : Block := .op .shl 3 3 6 ▷ .op .add 3 3 4 ▷ .op .add 3 7 3
def addressState (s : Bank w) :=
  gate (gate (gate s .shl 3 3 6) .add 3 3 4) .add 3 7 3

theorem addressSpec (s : Bank w) (z : Word w) : Does z address s (addressState s) 3 :=
  Does.seq (.op ..) (.seq (.op ..) (.op ..))

theorem addressVal {i j : ℕ} (ht : DigitTable m b off M) (hs : ProductState b off x y z s)
    (hi : i < radix b) (hj : j < radix b) (hu : s 3 = (i:Word w)) (hv : s 4 = (j:Word w)) :
    (addressState s 3).val = off + (i * radix b + j) := by
  have ho : off + (i*radix b+j) < m := by
    have hh := Nat.mul_le_mul_right (radix b) hi
    rw [Nat.succ_mul] at hh
    exact (Nat.add_lt_add_left ((Nat.add_lt_add_left hj _).trans_le hh) off).trans_le ht.room
  have ha : s 7 = (off:Word w) := by rw [← hs.base,castVal]
  change (alu .add (s 7) (alu .add (alu .shl (s 3) (s 6)) (s 4))).val = _
  rw [addEq,addEq,shiftLeft _ _ (hs.shift.trans_lt hs.width),hs.shift,hu,hv,ha,
    ← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,valNat (ho.trans_le ht.fits)]

def lookup (i j : ℕ) : Code :=
  .cpu (pick 3 0 i) ⋆ₘ .cpu (pick 4 1 j) ⋆ₘ .cpu address ⋆ₘ .read 3 3

theorem lookupSpec (ht : DigitTable m b off M) (hs : ProductState b off x y z s) (i j : ℕ) :
    ∃ t, Run m (lookup i j) s M t M (i+j+8) ∧ ProductState b off x y z t ∧
      t 3 = ((digit b x.val i * digit b y.val j : ℕ) : Word w) := by
  let u := digit b x.val i
  let v := digit b y.val j
  let s₁ := set s 3 (u:Word w)
  let s₂ := set s₁ 4 (v:Word w)
  let s₃ := addressState s₂
  have hx : Does (M 0) (pick 3 0 i) s s₁ (i+2) := by
    have h := pickSpec (d:=3) s (M 0) i (by decide) (by decide) hs.shift hs.mask 0
    rw [hs.first] at h
    exact h
  have hy : Does (M 0) (pick 4 1 j) s₁ s₂ (j+2) := by
    have h := pickSpec (d:=4) s₁ (M 0) j (by decide) (by decide)
      (show (s₁ 6).val = b from hs.shift) hs.mask 1
    rw [show s₁ 1 = y from hs.second] at h
    exact h
  have hs₂ : ProductState b off x y z s₂ :=
    ⟨hs.width,hs.first,hs.second,hs.acc,hs.mask,hs.shift,hs.base⟩
  have he : (s₃ 3).val = off + (u * radix b + v) :=
    addressVal ht hs₂ (digitLt _ _ _) (digitLt _ _ _) rfl rfl
  have hm : (s₃ 3).val < m := he.trans_lt
    ((Nat.add_lt_add_left (digitIndex _ _ _ _ _) _).trans_le ht.room)
  refine ⟨set s₃ 3 (M (s₃ 3).val),?_,⟨hs.width,hs.first,hs.second,hs.acc,hs.mask,
    hs.shift,hs.base⟩,?_⟩
  · rw [show i+j+8 = i+2+(j+2+(3+1)) by omega]
    exact .seq (.cpu hx) (.seq (.cpu hy) (.seq (.cpu (addressSpec s₂ _)) (.read s₃ M 3 3 hm)))
  · change M (s₃ 3).val = _
    rw [he]
    exact ht.read u (digitLt _ _ _) v (digitLt _ _ _)

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
