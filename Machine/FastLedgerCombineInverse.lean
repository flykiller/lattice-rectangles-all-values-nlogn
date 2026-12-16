import FastLedgerCombineAxes

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Combine
open Factors
variable {b : α → ℕ} {a' : α → ℕ} {ps : List ℕ}

def backward (k : ℕ) := Patch.result (count k+1) k (index k)
def decode (k i : ℕ) := Patch.reverse k (index k) k i
def dual (k i : ℕ) := decode k i ^ (count k-1) % (max k 1)

theorem indexUnit (hk : 0 < k) (u : Poles.U k) : index k (val u) < count k := by
  rw [index,count,(unit hk u).2,(unit hk u).1]
  exact ((Mixed.radix hk).code u).isLt

theorem decoded (hk : 0 < k) (u : Poles.U k) :
    decode k (index k (val u)) = val u := by
  refine Patch.present (valBound hk u) rfl ?_
  intro j hj he
  obtain ⟨v,hv⟩ := equivalent hk hj (he.symm ▸ indexUnit hk u)
  subst j
  rw [index,index,(unit hk v).2,(unit hk u).2] at he
  exact congrArg Poles.val ((Mixed.radix hk).code.injective (Fin.ext he))

theorem reverseEq (hk : 0 < k) (i : Ix (Mixed.radix hk).shape) :
    decode k i.val = val (Mixed.read (Mixed.tables hk) i.val) := by
  have hh := decoded hk ((Mixed.radix hk).code.symm i)
  rw [index,(unit hk _).2,Equiv.apply_symm_apply] at hh
  rw [Group.inverse,hh]

theorem inverseVal (hk : 0 < k) (u : Poles.U k) :
    val u ^ (count k-1) % k = val (u⁻¹) := by
  let : NeZero k := ⟨hk.ne'⟩
  have hv : 0 < count k := by rw [count,card hk]; exact Nat.totient_pos.mpr hk
  have he : u ^ (count k-1) = u⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel hv,count,card hk,← ZMod.card_units_eq_totient k]
    exact pow_card_eq_one
  rw [← Trial.valPow hk,he]

theorem dualEq (hk : 0 < k) (i : Ix (Mixed.radix hk).shape) :
    dual k i.val = val ((Mixed.read (Mixed.tables hk) i.val)⁻¹) := by
  rw [dual,max_eq_left hk,reverseEq hk i,inverseVal hk]

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
