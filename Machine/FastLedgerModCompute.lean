import FastLedgerModPower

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
namespace ModPower
open Panel.Ladder Cook.Power
variable {b : α → ℕ} {a' : α → ℕ}

theorem next (a k m : α → ℕ) (j : Fin 6) :
    Z (line (steps k) (states a k m)) (fun y ↦ states a k m y.1 (y.2.val+1) j) := by
  let E := line (steps k) (states a k m)
  have read := fun j ↦ Z.input (E:=E) j
  have hr : Num E (fun y ↦ Panel.Ladder.bits (k y.1)-y.2.val) := read 0
  have hk : Num E (fun y ↦ k y.1) := read 1
  have hd : Num E (fun y ↦ 2^(Panel.Ladder.bits (k y.1)-y.2.val)) := read 2
  have ha : Num E (fun y ↦ a y.1) := read 3
  have hm : Num E (fun y ↦ m y.1) := read 4
  have hv : Num E (fun y ↦ value (a y.1) (k y.1) (m y.1) y.2.val) := read 5
  have ht : Num E (fun y ↦ 2^(Panel.Ladder.bits (k y.1)-(y.2.val+1))) := by
    refine (hd.div (Num.const 2)).eq ?_
    intro y
    have hi : y.2.val < Panel.Ladder.bits (k y.1) := y.2.isLt
    rw [show Panel.Ladder.bits (k y.1)-y.2.val =
        Panel.Ladder.bits (k y.1)-(y.2.val+1)+1 by omega,pow_succ,Nat.mul_div_cancel _ (by decide)]
  fin_cases j
  · have hh : Num E (fun y ↦ Panel.Ladder.bits (k y.1)-(y.2.val+1)) :=
      (hr.sub (Num.const 1)).eq (fun _ ↦ Nat.sub_sub _ _ _)
    exact hh.val
  · exact hk.val
  · exact ht.val
  · exact ha.val
  · exact hm.val
  · have hh : Num E (fun y ↦ prefixAt (k y.1) (y.2.val+1)) := hk.div ht
    have he : Z E (fun y ↦ if prefixAt (k y.1) (y.2.val+1)%2=0 then 1 else 0) :=
      ((hh.mod (Num.const 2)).val.equal (Z.const 0)).eq (by simp only [Int.natCast_eq_zero, implies_true])
    have hu := Num.select he (Num.const 1) ha
    refine ((((hv.mul hv).mod hm).mul hu).mod hm).val.eq ?_
    intro y
    exact congrArg Nat.cast (nextValue (a y.1) (m y.1) (k:=k y.1) (i:=y.2.val) y.2.isLt).symm

theorem compute (ha : Num (SeriesWork.env W) a') (hk : Num (SeriesWork.env W) n)
    (hm : Num (SeriesWork.env W) b) (hpos : ∀ x, 0 < b x) :
    Num (SeriesWork.env W) (fun x ↦ a' x ^ n x % b x) := by
  have hl : Num (SeriesWork.env W) (steps n) := SeriesWork.clog (hk.add (Num.const 1))
  have hd := SeriesWork.shift hl (bitCost hk)
  have hu := (((hl.add hk).add hd).add ha).add hm
  obtain ⟨d,h⟩ := (SeriesWork.realize hu.val).narrow
  have hs : ∀ x, 2^32 ≤ W.N x → ∀ i ≤ steps n x, ∀ j,
      Width.Small (d*precision (W.N x)) (states a' n b x i j) := by
    intro x hx i _ j
    obtain ⟨t,he,ht⟩ := upper (a' x) (n x) (hpos x) i j
    rw [states,he]
    exact smallNatLe (h x hx) ht
  have hz : ∀ j, Z (SeriesWork.env W) (fun x ↦ states a' n b x 0 j) := by
    intro j
    fin_cases j
    · exact hl.val
    · exact hk.val
    · exact hd.val
    · exact ha.val
    · exact hm.val
    · exact ((Num.const 1).mod hm).val.eq (fun x ↦ congrArg Nat.cast (startValue (a' x) (n x) (b x)).symm)
  have he : Num (SeriesWork.env W) (fun x ↦ value (a' x) (n x) (b x) (steps n x)) :=
    SeriesWork.iterate (S:=states a' n b) (bitCost hk) (fun _ _ ↦ rfl)
      ⟨d,hs⟩ hz (next a' n b) 5
  exact he.eq (fun x ↦ finish ..)

end ModPower
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
