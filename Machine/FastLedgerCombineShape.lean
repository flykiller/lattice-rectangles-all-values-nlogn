import FastLedgerCombineLoop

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

def shapeAt (p q : ℕ) :=
  if p=2 ∧ 8 ≤ q then [2,q/4] else [Powers.width p q]

theorem shapeTwo (k : ℕ) : (Mixed.binary k).shape.dims = shapeAt 2 (2^(k+1)) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    have h : 8 ≤ 2^(k+2+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k+2+1)
    have he : 2^(k+2+1) / 4 = BinaryAxis.len k := by
      rw [show k+2+1=k+1+2 by omega,pow_add,show 2^2=(4:ℕ) by decide,Nat.mul_div_cancel _ (by decide)]
    rw [shapeAt,ite_eq_left ⟨rfl,h⟩,he]
    rfl

theorem shapePrime (hp : p'.Prime) (k : ℕ) :
    (primeAxes hp k).shape.dims = shapeAt p' (p'^(k+1)) := by
  by_cases he : p'=2
  · subst p'
    rw [primeAxes,dite_eq_left rfl,shapeTwo]
  have hw := (Powers.agree hp k).1
  rw [shapeAt,ite_eq_right (not_and_of_not_left _ he),hw,primeAxes,dite_eq_right he]
  rfl

theorem shapeCast (hp : p'.Prime) (he : k+1=l) :
    (Eq.mp (congrArg (fun n ↦ Radices (Poles.U (p'^n))) he)
      (primeAxes hp k)).shape.dims = shapeAt p' (p'^l) := by
  subst l
  exact shapePrime hp k

theorem shapeFactor (h : p' ∈ CRT.bases k) :
    (Mixed.factor k p' h).shape.dims = shapeAt p' (CRT.power k p') :=
  shapeCast (CRT.primePower h).1 (Nat.sub_add_cancel (CRT.primePower h).2.1)

def axes (k : ℕ) (ps : List ℕ) := ps.flatMap fun p ↦ shapeAt p (CRT.power k p)

theorem shapeAll (hd : ps.Nodup) (hs : ∀ p ∈ ps, p ∈ CRT.bases k) :
    (together k ps hd hs).shape.dims = axes k ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [together]
    change (Mixed.factor k p (hs _ List.mem_cons_self)).shape.dims ++
      (together k ps _ _).shape.dims = shapeAt p (CRT.power k p) ++ axes k ps
    rw [shapeFactor,ih]

theorem shape (hk : 0 < k) : (Mixed.radix hk).shape.dims = axes k (CRT.bases k) :=
  shapeAll (List.nodup_dedup _) (fun _ h ↦ h)

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
