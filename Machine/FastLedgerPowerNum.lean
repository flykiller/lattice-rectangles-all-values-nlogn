import FastLedgerPatchRun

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

namespace Powers
open Factors Trial
variable {b : α → ℕ} {a' : α → ℕ}

theorem field (h : Primes W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hu : ∀ x, (p x).Prime) (ht : Num W.env t) (hd : ∀ x, 0 < t x) (hi : Num W.env n) :
    Num (SeriesWork.env W) (fun x ↦ residue (p x) (t x) (n x)) := by
  have hh := ht.div (Num.const 4)
  have he : Z W.env (fun x ↦ if n x/(t x/4)=0 then 1 else 0) :=
    ((hi.div hh).val.equal (Z.const 0)).eq (by simp only [Int.natCast_eq_zero,implies_true])
  have hs : Num W.env (fun x ↦ signAt (t x) (n x)) :=
    Num.select he (Num.const 1) (ht.sub (Num.const 1))
  have hz := ModPower.compute (Num.const 5) (number (hi.mod hh)) (number ht) hd
  have hb : Num (SeriesWork.env W) (fun x ↦ binaryAt (t x) (n x)) :=
    ((number hs).mul hz).mod (number ht)
  have hr := ModPower.compute (number (h.seed hp hl hu)) (number (ht.div hp)) (number ht) hd
  have hg : Num (SeriesWork.env W) (fun x ↦ rootAt (p x) (t x)) :=
    (hr.mul (number (hp.add (Num.const 1)))).mod (number ht)
  have ho := ModPower.compute hg (number hi) (number ht) hd
  have two (i : ℕ) : (i:ℤ)=2 ↔ i=2 := by omega
  have hc : Z W.env (fun x ↦ if p x=2 then 1 else 0) :=
    (hp.val.equal (Z.const 2)).eq (by simp only [two,implies_true])
  exact Num.select (SeriesWork.scalar hc) hb ho

def baseAt (k : ℕ) := residue (least k) (primary k)
def sizeAt (k : ℕ) := width (least k) (primary k)

theorem primeBound (hb : 2 < l) (hk : k < l) : least k < l := by
  by_cases h : 1 < k
  · exact (Nat.le_of_dvd (by omega) (leastDvd h)).trans_lt hk
  have hk' : k ≤ 1 := by omega
  interval_cases k
  · exact hb
  · rw [least,Nat.minFac_one]
    exact hb

theorem sizeNum (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Num W.env (fun x ↦ sizeAt (p x)) :=
  (h.power hp hl).sub ((h.power hp hl).div (h.leastAt hp hl))

end Powers
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
