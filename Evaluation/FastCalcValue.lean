import FastCalcOutput
import T06Target

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Series
variable {W k : ℕ} {st : State W} {z : Fraction}
variable {M : Mem W} {f₀ : Bool → Bool → Fraction}

theorem signedRead (x : ℤ) :
    (x.toNat:ℂ)-((-x).toNat:ℂ) = (x:ℂ) := by
  exact_mod_cast (show (x.toNat:ℤ)-((-x).toNat:ℤ) = x by omega)

theorem readFraction (z : Fraction) (h : 0 < z.den) :
    ((z.re:ℂ) + Complex.I * (z.im:ℂ)) / (z.den.toNat:ℂ) = Series.val z := by
  have hd : (z.den.toNat:ℂ) = (z.den:ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg h.le
  rw [hd,div_eq_mul_inv,← Complex.ofReal_intCast z.den,← Complex.ofReal_inv]
  apply Complex.ext <;> simp [Series.val,div_eq_mul_inv]
  all_goals
    left
    rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast h.ne'),one_mul]

theorem five (hw : 0 < W) (h : Batch.results st.mem k (encode z)) (hd : 0 < z.den) :
    0 < (st.mem (k+4)).val ∧ T06.value st k = Series.val z := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := h
  have a : (st.mem (k+4)).val = z.den.toNat := uintOfDecoded hw h4
  refine ⟨by omega,?_⟩
  change (((st.mem k).val:ℂ) - (st.mem (k+1)).val + Complex.I *
    ((st.mem (k+2)).val - ((st.mem (k+3)).val:ℂ))) / (st.mem (k+4)).val = _
  rw [uintOfDecoded hw h0,uintOfDecoded hw h1,uintOfDecoded hw h2,uintOfDecoded hw h3,a,
    signedRead,signedRead,readFraction z hd]

theorem block (h : Batch.results M 0 (twenty f₀)) (w p : Bool) :
    Batch.results M (T06.offset w p) (encode (f₀ w p)) := by
  obtain ⟨a,b,c,d,e,l,m,n,o,r,s,t,u,v,j,x,y,z,k,q,_⟩ := h
  cases w <;> cases p
  · exact ⟨a,b,c,d,e,True.intro⟩
  · exact ⟨l,m,n,o,r,True.intro⟩
  · exact ⟨s,t,u,v,j,True.intro⟩
  · exact ⟨x,y,z,k,q,True.intro⟩

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
