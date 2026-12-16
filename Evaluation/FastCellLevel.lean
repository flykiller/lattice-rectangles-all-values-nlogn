import FastCellFragment

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N i j : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line

def levelCode (i j : ℕ) :=
  loadAt 0 i ⋆ₘ findTop ⋆ₘ storeAt j ⋆ₘ .cpu (.op .shl 2 3 2) ⋆ₘ storeAt (j+1)

def levelBlock (i j : ℕ) : Fragment where
  code _ _ := levelCode i j
  cost a _ := i + 2*j + 19 + 9*count a
  length a _ ha := by
    rw [levelCode,Code.len,Code.len,Code.len,Code.len,loadAtLen,findTopLen,
      storeAtLen,storeAtLen,Code.len,Block.len,count]
    omega
  cubic _ := (Cubic.const _).add ((Cubic.linear.times 5).times 9)

theorem levelRun (g : Size N w a c) (h : Ready m N s M)
    (hi : i < N) (hj : j+1 < N) (hp : 0 < (M i).val) :
    (levelBlock i j).Works a c m N s M (fun T ↦
      let l := Nat.log 2 (M i).val
      (T j).val = l ∧ (T (j+1)).val = 2^l ∧ ∀ k, k ≠ j → k ≠ j+1 → T k = M k) := by
  let l := Nat.log 2 (M i).val
  have hl : l < w := Nat.log_lt_of_lt_pow hp.ne' (M i).isLt
  have ht := h.tables.room.fits
  have hb := h.space
  have hr := loadAtSpec s M 0 (hi.trans hb) ht
  let r := set (scratch s i) 0 (M i)
  have he : r 0 = M i := rfl
  have hs : Registers N (digitBits N) r := ⟨h.regs.shift,h.regs.mask,h.regs.base⟩
  obtain ⟨t,b,hu,hc,hts,_,ht2⟩ :=
    findTopSpec h.tables.room h.tables.extra hs (by rw [he]; exact hp) g.digits.2
  rw [he] at ht2
  let U := Function.update M j (t 2)
  let v := gate (scratch t j) .shl 2 3 2
  have hv : Run m (.cpu (.op .shl 2 3 2)) (scratch t j) U v U 1 := .cpu (.op ..)
  have hv2 : v 2 = ((2^l:ℕ):Word w) := by
    change alu .shl (wrap w 1) (t 2) = _
    rw [wrapEq,Nat.cast_one,ht2,power hl,Nat.cast_pow,Nat.cast_ofNat]
  have hw := storeAtSpec t M (by omega : j < m) ht
  have hz := storeAtSpec v U (hj.trans hb) ht
  refine ⟨_,_,_,hr.seq (hu.seq (hw.seq (hv.seq hz))),?_,
    ⟨⟨hts.shift,hts.mask,hts.base⟩,(h.tables.below (by omega : j < N) _).below hj _⟩,?_⟩
  · change _ ≤ i + 2*j + 19 + 9*count a
    omega
  · refine ⟨?_,?_,?_⟩
    · rw [Function.update_of_ne (by omega : j ≠ j+1),show U j = t 2 from
        Function.update_self ..,ht2]
      exact valNat (hl.trans Nat.lt_two_pow_self)
    · rw [Function.update_self,hv2]
      exact valNat (Nat.pow_lt_pow_right (by decide) hl)
    · intro k hk hk'
      rw [Function.update_of_ne hk',show U k = M k from Function.update_of_ne hk _ _]

end Cells
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
