import FastRamFillRow

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off i k : ℕ} {M L : Mem w} {s : Bank w}

def fillTable : Code := .loop 0 (.cpu rowInit ⋆ₘ fillRow ⋆ₘ .cpu rowEnd)

theorem fillTableSpec (hl : Layout w m b off) (hs : RowStart b off i s)
    (hf : Filled b off (i*radix b) M L) (hk : i+k = radix b) :
    ∃ t T, Run m fillTable s L t T ((8*radix b+10)*k+1) ∧
      RowStart b off (radix b) t ∧ Filled b off (radix b*radix b) M T := by
  induction k generalizing i s L with
  | zero =>
    rw [Nat.add_zero] at hk
    subst i
    rw [Nat.mul_zero]
    exact ⟨s,L,.stop (by rw [hs.remaining,Nat.sub_self,Nat.cast_zero,Fin.val_zero]),hs,hf⟩
  | succ k ih =>
    have hi : i < radix b := by omega
    have hv : (s 0).val ≠ 0 := by
      rw [hs.remaining,valNat ((Nat.sub_le _ _).trans_lt hl.small)]
      omega
    obtain ⟨u,U,hu,hv',hg⟩ := fillRowSpec (k:=radix b) hl hi (hs.first hl) hf (Nat.zero_add _)
    rw [← Nat.succ_mul] at hg
    obtain ⟨t,T,hr,ht,hn⟩ := ih (hv'.next hi) hg (by omega)
    rw [show (8*radix b+10)*(k+1)+1 =
      (3+(8*radix b+1+3))+3+((8*radix b+10)*k+1) by rw [Nat.mul_succ]; omega]
    exact ⟨t,T,.more hv (.seq (.cpu (rowInitSpec s (L 0)))
      (.seq hu (.cpu (rowEndSpec u (U 0))))) hr,ht,hn⟩

def tableInit : Block :=
  .one 0 ▷ .op .shl 0 0 6 ▷ .op .sub 4 4 4 ▷ .op .band 5 7 7

def initial (s : Bank w) :=
  gate (gate (gate (set s 0 (wrap w 1)) .shl 0 0 6) .sub 4 4 4) .band 5 7 7

def tableMask : Block :=
  .one 5 ▷ .op .shl 5 5 6 ▷ .one 3 ▷ .op .sub 5 5 3

def masked (s : Bank w) :=
  gate (set (gate (set s 5 (wrap w 1)) .shl 5 5 6) 3 (wrap w 1)) .sub 5 5 3

theorem initialSpec (hl : Layout w m b off) (hb : (s 6).val = b) (ho : (s 7).val = off)
    (z : Word w) : Does z tableInit s (initial s) 4 ∧ RowStart b off 0 (initial s) := by
  refine ⟨.seq (.one ..) (.seq (.op ..) (.seq (.op ..) (.op ..))),⟨?_,?_,hb,ho⟩,?_⟩
  · change alu .shl (wrap w 1) (s 6) = _
    rw [shiftLeft _ _ (hb.trans_lt hl.shift),hb,wrapEq,Nat.cast_one,one_mul,Nat.sub_zero]
  · change alu .sub (s 4) (s 4) = _
    rw [subEq,sub_self,Nat.cast_zero]
  · change alu .band (s 7) (s 7) = _
    rw [selfAnd,Nat.zero_mul,Nat.add_zero,← ho,castVal]

theorem maskSpec (hl : Layout w m b off) (hs : RowStart b off (radix b) s) (z : Word w) :
    Does z tableMask s (masked s) 4 ∧ (masked s 5).val = radix b - 1 ∧
      (masked s 6).val = b ∧ (masked s 7).val = off := by
  refine ⟨.seq (.one ..) (.seq (.op ..) (.seq (.one ..) (.op ..))),?_,hs.shift,hs.base⟩
  have hp : 1 ≤ radix b := Nat.one_le_two_pow
  change (alu .sub (alu .shl (wrap w 1) (s 6)) (wrap w 1)).val = _
  rw [shiftLeft _ _ (hs.shift.trans_lt hl.shift),hs.shift,wrapEq,Nat.cast_one,one_mul,subEq,
    ← Nat.cast_one (R:=Word w),← Nat.cast_sub hp,valNat ((Nat.sub_le _ _).trans_lt hl.small)]

def buildTable : Code := .cpu tableInit ⋆ₘ fillTable ⋆ₘ .cpu tableMask
def fillTicks (b : ℕ) := 8*(radix b*radix b)+10*radix b+9

theorem buildTableSpec (hl : Layout w m b off) (hb : (s 6).val = b) (ho : (s 7).val = off)
    (M : Mem w) :
    ∃ t T, Run m buildTable s M t T (fillTicks b) ∧ DigitTable m b off T ∧
      (∀ a, a < off ∨ off+radix b*radix b ≤ a → T a = M a) ∧
      (t 5).val = radix b - 1 ∧ (t 6).val = b ∧ (t 7).val = off := by
  obtain ⟨h₁,h₂⟩ := initialSpec hl hb ho (M 0)
  have he : Filled b off (0*radix b) M M := by rw [Nat.zero_mul]; exact Filled.start _ _ _
  obtain ⟨u,T,hu,hs,hf⟩ := fillTableSpec (k:=radix b) hl h₂ he (Nat.zero_add _)
  obtain ⟨hm,hk⟩ := maskSpec hl hs (T 0)
  refine ⟨masked u,T,?_,hf.table hl,hf.outside,hk⟩
  rw [show fillTicks b = 4+((8*radix b+10)*radix b+1+4) by unfold fillTicks; ring]
  exact .seq (.cpu h₁) (.seq hu (.cpu hm))

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
