import FastLedgerLayout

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
namespace Layers
variable {xs ys : α → List ℤ} {idx size : α → ℕ}

theorem replaceTail (V : Image) (k j : ℕ) {u v : List ℤ} (h : u.length = v.length) :
    (V.fill k (pair j u)).fill (k+3+u.length) v =
      V.fill k (front j u ++ v) := by
  rw [frontEq,show k+3+u.length = k+(front j u).length by rw [frontLen];omega]
  exact Frame.Buffer.overwriteAfter _ _ _ _ _ h

theorem swap (V : Image) (k j : ℕ) {u v : List ℤ} (h : u.length = v.length) :
    Function.update
      (((V.fill k (pair j u)).fill (k+3+u.length) v).fill (k+2) ((v.length:ℤ)::v))
      (k+1) ((j+1:ℕ):ℤ) = V.fill k (pair (j+1) v) := by
  rw [replaceTail _ _ _ h,front,List.append_assoc,Image.append]
  change Function.update (((V.fill k [1,(j:ℤ)]).fill (k+2)
    (((u.length:ℤ)::u)++v)).fill (k+2) ((v.length:ℤ)::v)) _ _ = _
  rw [replaceLeft _ _ _ _ _ (by simp only [List.length_cons,h])]
  change Function.update ((V.fill k [1]).fill (k+1)
    ((j:ℤ)::(((v.length:ℤ)::v)++v))) (k+1) _ = _
  rw [Frame.Buffer.replaceFirst]
  rfl

def now (X : Frame α) (n idx : α → ℕ) (xs : α → List ℤ) :=
  X.after n (fun x ↦ pair (idx x) (xs x))

def last (X : Frame α) (n idx : α → ℕ) (xs ys : α → List ℤ) :=
  (now X n idx xs).after (tailAt n xs) ys

def copied (X : Frame α) (n idx : α → ℕ) (xs ys : α → List ℤ) :=
  (last X n idx xs ys).after (part n) (fun x ↦ ((ys x).length:ℤ)::ys x)

theorem prior (X : Frame α) (n idx : α → ℕ) (xs : α → List ℤ) (x : α) (hi : i < n x) :
    (now X n idx xs).data x i = X.data x i :=
  Image.outside _ _ _ (Or.inl hi)

theorem still (X : Frame α) (n idx : α → ℕ) (xs ys : α → List ℤ) (x : α) (hi : i < n x+2) :
    (copied X n idx xs ys).data x i = (now X n idx xs).data x i := by
  change (((now X n idx xs).data x).fill (n x+3+(xs x).length) (ys x)).fill (n x+2)
    (((ys x).length:ℤ)::ys x) i = _
  rw [Image.outside _ _ _ (by omega),Image.outside _ _ _ (by omega)]

end Layers
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
