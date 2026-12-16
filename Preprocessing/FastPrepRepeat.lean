import FastPrepCheck

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

def repeatCode (u v : Fragment) : Fragment where
  code a c := u.code a c ⋆ₘ .loop 0 (v.code a c ⋆ₘ u.code a c)
  cost a c := u.cost a c + (v.cost a c + u.cost a c + 3)
  length a c ha := by
    rw [Code.len,Code.len,Code.len]
    exact Nat.add_le_add (u.length a c ha)
      (Nat.add_le_add (Nat.add_le_add (v.length a c ha) (u.length a c ha)) le_rfl)
  cubic c := (u.cubic c).add (((v.cubic c).add (u.cubic c)).add (Cubic.const _))

variable {steps : ℕ → ℕ} {valid : ℕ → Mem w → Prop} {body : Code} {d F : ℕ}

def Advances (m N d F : ℕ) (body : Code) (steps : ℕ → ℕ)
    (valid : ℕ → Mem w → Prop) : Prop :=
  ∀ i < d, ∀ {s M}, Ready m N s M → valid i M →
    ∃ r T b, Run m body s M r T b ∧ b+3+F*steps i ≤ F*steps (i+1) ∧
      Ready m N r T ∧ valid (i+1) T ∧ ((r 0).val ≠ 0 ↔ i+1 < d)

theorem repeatFrom (h : Advances m N d F body steps valid) (hi : i+k = d)
    (hr : Ready m N s M) (hv : valid i M) (hg : (s 0).val ≠ 0 ↔ i < d) :
    ∃ t T b, Run m (.loop 0 body) s M t T b ∧ b+F*steps i ≤ 1+F*steps d ∧
      Ready m N t T ∧ valid d T := by
  induction k generalizing i s M with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    have hz : (s 0).val = 0 := by
      by_contra ht
      exact (lt_irrefl d) (hg.mp ht)
    exact ⟨_,_,_,.stop hz,le_rfl,hr,hv⟩
  | succ k ih =>
    have hd : i < d := by omega
    obtain ⟨r,R,j,hj,hb,hr',hv',he⟩ := h i hd hr hv
    have hs : Ready m N (gate r .sub 3 3 3) R :=
      ⟨⟨hr'.regs.shift,hr'.regs.mask,hr'.regs.base⟩,hr'.tables⟩
    obtain ⟨t,T,b,ht,hu,hy,hz⟩ := ih (i := i+1) (by omega) hs hv' he
    exact ⟨_,_,_,.more (hg.mpr hd) hj ht,by omega,hy,hz⟩
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
