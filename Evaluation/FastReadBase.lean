import FastScriptPlace
import FastCellLevel

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line

/-- An indirect read follows the address in a scratch cell. The payload
    can be anywhere in the allotted memory, even above the arithmetic tables. -/
def follow (i j : ℕ) : Fragment where
  code _ _ := loadAt 0 i ⋆ₘ .read 2 0 ⋆ₘ storeAt j
  cost _ _ := i+3+(1+(j+3))
  length _ _ _ := by rw [Code.len,Code.len,loadAtLen,storeAtLen,Code.len]
  cubic _ := Cubic.const _

theorem followSpec (h : Ready m N s M) (hi : i < N) (hj : j < N)
    (hk : k < m) (he : M i = (k:Word w)) :
    (follow i j).Works a c m N s M
      (fun T ↦ T j = M k ∧ ∀ l, l ≠ j → T l = M l) := by
  have ht := h.tables.room.fits
  have hr := loadAtSpec s M 0 (hi.trans h.space) ht
  let r := set (scratch s i) 0 (M i)
  have he' : (r 0).val = k := by
    change (M i).val = k
    rw [he,valNat (hk.trans_le ht)]
  have hu := Run.read (m:=m) r M 2 0 (he'.trans_lt hk)
  rw [he'] at hu
  let t := set r 2 (M k)
  have hw := storeAtSpec t M (hj.trans h.space) ht
  exact ⟨_,_,_,hr.seq (hu.seq hw),le_rfl,⟨⟨h.regs.shift,h.regs.mask,h.regs.base⟩,
    h.tables.below hj _⟩,Function.update_self ..,fun _ e ↦ Function.update_of_ne e _ _⟩

/-- Scratch storage starts at k and ends just before N. The front nine
    words are shared by all arithmetic calls. -/
def Keeps (N k : ℕ) (M T : Mem w) : Prop :=
  ∀ i ≥ 9, i < k ∨ N ≤ i → T i = M i

theorem Keeps.chain {T U : Mem w} (h : Keeps N k M T) (g : Keeps N j T U)
    (hj : k ≤ j) : Keeps N k M U := by
  intro l hl hp
  rw [g l hl (by omega),h l hl hp]

theorem Keeps.single {T : Mem w} (hk : k < N)
    (h : ∀ i ≥ 9, i ≠ k → T i = M i) : Keeps N k M T :=
  fun i hi e ↦ h i hi (by omega)

end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
