import FastLedgerPowerAxes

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

namespace Patch
variable {xs ys : α → List ℤ} {idx size loc : α → ℕ} {value : α → ℤ}
variable {F : Codec γ} {A : α → ℕ → γ} {J : α → ℕ → ℕ} {B : α → ℕ → ℤ}

def applied (u v : List ℤ) (i : ℕ) (z : ℤ) :=
  i < u.length ∧ v = u.set i z

theorem replace (V : Image) (k : ℕ) {u v : List ℤ} {z : ℤ} (h : applied u v i z) :
    Function.update (V.fill k u) (k+i) z = V.fill k v := by
  obtain ⟨hl,rfl⟩ := h
  induction u generalizing V k i with
  | nil => simp at hl
  | cons x u ih =>
    cases i with
    | zero =>
      rw [List.set_cons_zero,Image.fill,Image.fill,Nat.add_zero,Image.patch _ _ _ (by omega),
        Nat.add_zero,Function.update_idem]
    | succ i =>
      rw [List.set_cons_succ,Image.fill,Image.fill,show k+(i+1)=k+1+i by omega,ih _ _ (by simpa using hl)]

def words (i : ℕ) (u : List ℤ) : List ℤ := 1 :: (i:ℤ) :: u

def phase (X : Frame α) (n idx : α → ℕ) (xs : α → List ℤ) :=
  X.after n (fun x ↦ words (idx x) (xs x))

theorem clock (V : Image) (k i : ℕ) (u : List ℤ) :
    V.fill k (words i u) (k+1) = i := Image.inside (i:=1) (xs:=words i u) rfl _ _

theorem tick (V : Image) (k i : ℕ) (u : List ℤ) :
    Function.update (V.fill k (words i u)) (k+1) ((i+1:ℕ):ℤ) =
      V.fill k (words (i+1) u) := replace _ _ (i:=1) ⟨by simp [words],rfl⟩

theorem put (V : Image) (k j : ℕ) {u v : List ℤ} {z : ℤ} (h : applied u v i z) :
    Function.update (V.fill k (words j u)) (k+2+i) z = V.fill k (words j v) := by
  rw [show k+2+i=k+(i+2) by omega]
  exact replace _ _ ⟨by simpa [words] using h.1,by rw [h.2];rfl⟩

end Patch
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
