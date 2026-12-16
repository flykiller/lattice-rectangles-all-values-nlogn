import FastPrepArctan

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


namespace Machin
variable {b : ℕ}


def row (b : ℕ) (n : α → ℕ) (x : α) := values b (n x)

theorem advance (b : ℕ) (n : α → ℕ) (j : Fin 6) :
    Z (line n (row b n)) (fun y ↦ row b n y.1 (y.2.val+1) j) := by
  let E := line n (row b n)
  have read := fun j ↦ Z.input (E := E) j
  have count : Num E (fun y ↦ n y.1-y.2.val) := read 0
  have index : Num E (fun y ↦ y.2.val) := read 1
  have denom : Num E (fun y ↦ 2^(2*n y.1)) := read 2
  let a := fun y : Frame.Step n ↦ Seeds.arc b (2^(2*n y.1)) y.2.val
  have power : Num E (fun y ↦ (a y).power) := read 3
  have sign : Z E (fun y ↦ (a y).sign) := read 4
  have sum : Z E (fun y ↦ (a y).acc) := read 5
  fin_cases j
  · have hh : Num E (fun y ↦ n y.1-(y.2.val+1)) :=
      (count.sub (Num.const 1)).eq (by intro; rw [Nat.sub_sub])
    exact hh.val
  · exact (index.add (Num.const 1)).val
  · exact denom.val
  · have h := (power.mul (Num.const b)).mul (Num.const b)
    apply h.val.eq
    intro y
    change _ = (↑(Seeds.arc b (2^(2*n y.1)) (y.2.val+1)).power:ℤ)
    simp only [a,Seeds.arc,Nat.fold_succ]
  · apply sign.neg.eq
    intro y
    change _ = (Seeds.arc b (2^(2*n y.1)) (y.2.val+1)).sign
    simp only [a,Seeds.arc,Nat.fold_succ]
  · have q := denom.div (power.mul (((Num.const 2).mul index).add (Num.const 1)))
    apply (sum.add (sign.mul q.val)).eq
    intro y
    change _ = (Seeds.arc b (2^(2*n y.1)) (y.2.val+1)).acc
    simp only [a,Seeds.arc,Nat.fold_succ]

theorem arc (hb : 2 ≤ b) (hu : b ≤ 3) (h : Num (env W) n) (hs : Scale.Sized W n) :
    Z (env W) (fun x ↦ (Seeds.arc b (2^(2*n x)) (n x)).acc) := by
  apply SeriesWork.iterate (S := row b n) hs (fun _ _ ↦ rfl) _ (start b h hs)
    (advance b n) 5
  obtain ⟨D,t⟩ := scaleAdd (scaleMul hs 4) 2
  exact ⟨D,fun x hx _ hi j ↦ (loopSize hb hu hi j).up (t x hx)⟩

end Machin
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
