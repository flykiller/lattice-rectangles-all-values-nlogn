import FastReadBase

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line
variable {u v : Fragment} {P : Mem w → Prop}

/-- loadAt sets register 3 to one. The taken branch clears it explicitly,
    so exactly one branch runs even when a branch changes the condition. -/
def chooseCode (k : ℕ) (u v : Fragment) : Fragment where
  code a c := loadAt 0 k ⋆ₘ
    .guard 0 (u.code a c ⋆ₘ .cpu (.op .sub 3 3 3)) ⋆ₘ .guard 3 (v.code a c)
  cost a c := k+6+(u.cost a c + v.cost a c)
  length a c ha := by
    have := u.length a c ha
    have := v.length a c ha
    rw [Code.len,Code.len,loadAtLen,Code.len,Code.len,Code.len,Code.len,Block.len]
    omega
  cubic c := (Cubic.const _).add ((u.cubic c).add (v.cubic c))

theorem chooseYes (h : Ready m N s M) (hk : k < N) (he : (M k).val ≠ 0)
    (hu : ∀ t, Ready m N t M → u.Works a c m N t M P) :
    (chooseCode k u v).Works a c m N s M P := by
  let r := set (scratch s k) 0 (M k)
  have hl := loadAtSpec s M 0 (hk.trans h.space) h.tables.room.fits
  obtain ⟨t,T,b,ht,hb,hr,hp⟩ :=
    hu r ⟨⟨h.regs.shift,h.regs.mask,h.regs.base⟩,h.tables⟩
  have hc : Run m (.cpu (.op .sub 3 3 3)) t T (gate t .sub 3 3 3) T 1 := .cpu (.op ..)
  refine ⟨_,_,_,hl.seq ((Run.take (r:=0) he (ht.seq hc)).seq
    (.skip (clear t 3))),?_,⟨⟨hr.regs.shift,hr.regs.mask,hr.regs.base⟩,hr.tables⟩,hp⟩
  change _ ≤ k+6+(u.cost a c+v.cost a c)
  omega

theorem chooseNo (h : Ready m N s M) (hk : k < N) (he : (M k).val = 0)
    (hv : ∀ t, Ready m N t M → v.Works a c m N t M P) :
    (chooseCode k u v).Works a c m N s M P := by
  let r := set (scratch s k) 0 (M k)
  have hl := loadAtSpec s M 0 (hk.trans h.space) h.tables.room.fits
  have hw : 0 < w := by
    have hm := h.tables.room.fits
    have := h.space
    by_contra! h'
    rw [show w = 0 by omega,pow_zero] at hm
    omega
  have hr : (r 3).val ≠ 0 := by
    change (wrap w 1).val ≠ 0
    rw [wrapEq,Nat.cast_one,oneVal hw]
    decide
  obtain ⟨t,T,b,ht,hb,hr',hp⟩ :=
    hv r ⟨⟨h.regs.shift,h.regs.mask,h.regs.base⟩,h.tables⟩
  refine ⟨_,_,_,hl.seq ((Run.skip (s:=r) (r:=0) he).seq
    (.take (r:=3) hr ht)),?_,hr',hp⟩
  change _ ≤ k+6+(u.cost a c+v.cost a c)
  omega

end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
