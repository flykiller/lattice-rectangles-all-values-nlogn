import FastDivisionPreprocess

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off a N i k : ℕ} {s : Bank w} {M : Mem w}

structure AuxRoom (m N b w : ℕ) : Prop where
  fits : m ≤ 2^w
  room : tableSpace N + 2*radix b ≤ m

theorem auxRoomOf (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N) :
    AuxRoom (divisionSpace N) N (digitBits N) w :=
  ⟨(divisionRoom hn ha he).2.le,(divisionRoom hn ha he).1⟩

theorem AuxRoom.locate (hr : AuxRoom m N b w) {x y : Word w} (hx : x.val = tableSpace N)
    (hy : y.val < 2*radix b) :
    (alu .add x y).val = tableSpace N + y.val ∧ tableSpace N + y.val < m := by
  have hh := (Nat.add_lt_add_left hy (tableSpace N)).trans_le hr.room
  refine ⟨?_,hh⟩
  have hu : x = (tableSpace N : Word w) := by rw [← hx,castVal]
  rw [addEq,hu,← valNat (hh.trans_le hr.fits),Nat.cast_add,castVal]

def auxBase : Block :=
  .op .add 4 7 7 ▷ .one 3 ▷ .op .sub 4 4 3 ▷ .op .sub 4 4 3

def atAux (s : Bank w) :=
  gate (gate (set (gate s .add 4 7 7) 3 (wrap w 1)) .sub 4 4 3) .sub 4 4 3

theorem auxBaseSpec (hr : AuxRoom m N b w) (hs : Registers N b s) (z : Word w) :
    Does z auxBase s (atAux s) 4 ∧ Registers N b (atAux s) ∧ (atAux s 4).val = tableSpace N ∧
    atAux s 0 = s 0 ∧ atAux s 1 = s 1 ∧ atAux s 2 = s 2 := by
  refine ⟨.seq (.op ..) (.seq (.one ..) (.seq (.op ..) (.op ..))),
    ⟨hs.shift,hs.mask,hs.base⟩,?_,rfl,rfl,rfl⟩
  have hp : 0 < radix b := by unfold radix; positivity
  have h := hr.room.trans hr.fits
  have ht := valNat (show tableSpace N < 2^w by omega)
  have he : s 7 = ((N+2:ℕ):Word w) := by rw [← hs.base,castVal]
  change (alu .sub (alu .sub (alu .add (s 7) (s 7)) (wrap w 1)) (wrap w 1)).val = _
  apply Eq.trans _ ht
  apply congrArg Fin.val
  rw [subEq,subEq,addEq,he,wrapEq,tableSpace]
  push_cast
  ring

theorem bitLengthHigh {x : ℕ} (h : 0 < x / radix b) :
    bitLength x = b + bitLength (x / radix b) := by
  have hx := h.trans_le (Nat.div_le_self x _)
  have hh := (Nat.le_div_iff_mul_le (by unfold radix; positivity : 0 < radix b)).mp
    (show 1 ≤ x / radix b from h)
  rw [one_mul] at hh
  have hb : b ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hh
  rw [bitsOfPos hx,bitsOfPos h,radix,Nat.log_div_base_pow]
  omega

def digitAddr : Block := .op .band 2 0 5 ▷ .op .add 2 4 2
def atDigit (s : Bank w) := gate (gate s .band 2 0 5) .add 2 4 2

def advanceDigit : Block := .op .add 2 1 2 ▷ .op .add 1 1 6 ▷ .op .shr 0 0 6
def shiftedDigit (s : Bank w) :=
  gate (gate (gate s .add 2 1 2) .add 1 1 6) .shr 0 0 6

def readLength : Code := .cpu digitAddr ⋆ₘ .read 2 2 ⋆ₘ .cpu advanceDigit

theorem readLengthSpec (hr : AuxRoom m N b w) (hu : AuxData N b M) (hs : Registers N b s)
    (hb : (s 4).val = tableSpace N) :
    ∃ t, Run m readLength s M t M 6 ∧ Registers N b t ∧ (t 4).val = tableSpace N ∧
      (t 0).val = (s 0).val / radix b ∧ t 1 = s 1 + (b:Word w) ∧
      t 2 = s 1 + (bitLength ((s 0).val % radix b):Word w) := by
  let i := (s 0).val % radix b
  have hi : i < radix b := Nat.mod_lt _ (by unfold radix; positivity)
  have hm := digitMask (s 0) (s 5) hs.mask
  obtain ⟨he,hj⟩ := hr.locate hb (show (alu .band (s 0) (s 5)).val < 2*radix b by
    rw [hm]; change i < _; omega)
  rw [hm] at he hj
  have hc : (atDigit s 2).val = tableSpace N+i := he
  let r := set (atDigit s) 2 (M (atDigit s 2).val)
  have hh : r 2 = (bitLength i:Word w) := by
    change M (atDigit s 2).val = _
    rw [hc,hu.length i hi]
  refine ⟨shiftedDigit r,.seq (.cpu (.seq (.op ..) (.op ..)))
    (.seq (.read _ _ _ _ (hc.trans_lt hj)) (.cpu (.seq (.op ..) (.seq (.op ..) (.op ..))))),
    ⟨hs.shift,hs.mask,hs.base⟩,hb,?_,?_,?_⟩
  · change (alu .shr (s 0) (s 6)).val = _
    rw [shift,hs.shift,radix]
  · change alu .add (s 1) (s 6) = _
    rw [addEq,← hs.shift,castVal]
  · change alu .add (s 1) (r 2) = _
    rw [addEq,hh]


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
