import FastPrepRootDigit

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace BinaryRoot
def count (n : α → ℕ) (x : α) := depth (n x)

theorem sized (hn : Num (env W) n) : Scale.Sized W (count n) :=
  sizedLog (hn.add (Num.const 1))

theorem small (hn : Num (env W) n) :
    ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ count n x, ∀ j,
      Width.Small (D*precision (W.N x)) (row n x i j) := by
  obtain ⟨D,t⟩ := sized hn
  refine ⟨D,?_⟩
  intro x hx i _ j
  have he : depth (n x) ≤ D*precision (W.N x) := t x hx
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hm := (enough (n x)).le.trans hp
  fin_cases j
  · exact TransferWidth.smallNat ((Nat.sub_le _ _).trans (Nat.lt_two_pow_self.le.trans hp))
  · exact TransferWidth.smallNat hm
  · exact TransferWidth.smallNat ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le (depth (n x)) i)).trans hp)
  · exact TransferWidth.smallNat ((Nat.div_le_self _ _).trans ((Nat.sqrt_le_self _).trans hm))

theorem start (hn : Num (env W) n) (j : Fin 4) :
    Z (env W) (fun x ↦ row n x 0 j) := by
  have hd : Num (env W) (count n) := clog (hn.add (Num.const 1))
  fin_cases j
  · exact hd.val
  · exact hn.val
  · exact (shift hd (sized hn)).val
  · apply (Num.const 0).val.eq
    intro x
    have h := (Nat.sqrt_le_self _).trans_lt (enough (n x))
    change (↑(0:ℕ):ℤ) = ↑((n x).sqrt / 2^depth (n x))
    rw [Nat.div_eq_of_lt h]

theorem step (n : α → ℕ) (j : Fin 4) :
    Z (line (count n) (row n)) (fun y ↦ row n y.1 (y.2.val+1) j) := by
  let E := line (count n) (row n)
  have read := fun j ↦ Z.input (E := E) j
  have hc : Num E (fun y ↦ depth (n y.1)-y.2.val) := read 0
  have hm : Num E (fun y ↦ n y.1) := read 1
  have hu : Num E (fun y ↦ unit (n y.1) y.2.val) := read 2
  have hp : Num E (fun y ↦ part (n y.1) y.2.val) := read 3
  have hv : Num E (fun y ↦ unit (n y.1) (y.2.val+1)) :=
    (hu.div (Num.const 2)).eq (fun y ↦ (half y.2.isLt).symm)
  fin_cases j
  · have ht : Num E (fun y ↦ depth (n y.1)-(y.2.val+1)) :=
      (hc.sub (Num.const 1)).eq (by intro; rw [Nat.sub_sub])
    exact ht.val
  · exact hm.val
  · exact hv.val
  · have a := (Num.const 2).mul hp
    have b := (a.add (Num.const 1)).mul hv
    have f : Num E (fun y ↦ part (n y.1) (y.2.val+1)) := by
      apply (Num.select (hm.val.lt (b.mul b).val) a (a.add (Num.const 1))).eq
      intro y
      simp only [Nat.cast_lt]
      exact (next y.2.isLt).symm
    exact f.val

end BinaryRoot

theorem squareRoot (hn : Num (env W) n) : Num (env W) (fun x ↦ (n x).sqrt) := by
  open BinaryRoot in
    have ht := iterate (S := BinaryRoot.row n) (BinaryRoot.sized hn) (fun _ _ ↦ rfl)
      (BinaryRoot.small hn) (BinaryRoot.start hn) (BinaryRoot.step n) 3
    apply ht.eq
    intro x
    change (↑(BinaryRoot.part (n x) (BinaryRoot.depth (n x))):ℤ) = _
    simp only [BinaryRoot.part,BinaryRoot.unit,Nat.sub_self,pow_zero,Nat.div_one]

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
