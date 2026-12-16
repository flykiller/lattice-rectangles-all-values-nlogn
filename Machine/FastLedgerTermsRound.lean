import FastLedgerTermsIssue

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 116000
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
namespace Terms
open Strand
variable {b H I J D A R : α → ℕ} {a' b' d' e' r l : ℕ}
variable {ord wt variableSide : Bool} {u v : α → Digits.Code} {P Q : α → Prop}
namespace Scan
variable {d'' : ℕ} {p' : Pair}

def round (k : ℕ) (u : Bins.Sample) : Bins.Sample :=
  (u.1,ZTransform.shrink (2^Digits.extra k) u.2)

theorem sampleZero (B : ℕ) : sample B (Digits.num 0) = 0 := by
  simp only [sample,Digits.num,Nat.cast_zero,zero_mul]
  rfl

theorem sampleCache (B : ℕ) (u : Digits.Code) :
    sample B (Cached.save B u) = sample B u := by
  simp only [sample,Cached.save,Cached.stored,ite_eq_right (by omega : ¬B+2 ≤ B)]

theorem sampleSum (B : ℕ) (l : List Pair) (f : Pair → Digits.Code) :
    (l.map (fun p ↦ sample B (f p))).sum =
      ((l.map (fun p ↦ (f p).bound)).sum,(l.map (fun p ↦ (f p).eval B)).sum) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rfl

theorem combine (B : ℕ) (l : List Pair) (f : Pair → Digits.Code) :
    sample B (Digits.combine l f) =
      round l.length (l.map (fun p ↦ sample (B+Digits.extra l.length) (f p))).sum := by
  rw [sampleSum]
  rfl

def snapshot (variableSide ord wt : Bool) (N d k : ℕ) :=
  round (count N d) (Bins.accumulate (address variableSide N d)
    (stream variableSide ord wt N d) (size N d) k)

def weights (N d : ℕ) (ord wt : Bool) :=
  Machine.row (Memo.build N) N d ord wt

theorem fixedEq (N d : ℕ) (ord wt : Bool) :
    snapshot false ord wt N d 0 = sample (Machine.magnitude N) (weights N d ord wt).head := by
  let l := Sparse.support N.sqrt d
  let f := term false ord wt N d
  let g := term true ord wt N d
  change _ = sample (Machine.magnitude N) (Cached.save (Machine.magnitude N) (Machine.fixed l.length (Machine.gather d l f g)))
  rw [sampleCache]
  rw [(Machine.gatherSpec d l f g).2.2.1,combine]
  unfold l
  rw [sum]
  simp only [snapshot,Bins.accumulate,address,Bool.false_eq_true,ite_false,ite_true,stream]
  rfl

theorem cellEq (N : ℕ) (hk : k < d') (ord wt : Bool) :
    snapshot true ord wt N d' k = sample (Machine.magnitude N)
      (Machine.atKey (weights N d' ord wt) k) := by
  let l := Sparse.support N.sqrt d'
  let f := term false ord wt N d'
  let g := term true ord wt N d'
  have he : Machine.atKey (weights N d' ord wt) k =
      Cached.save (Machine.magnitude N) (Machine.cell l.length (Machine.gather d' l f g) k) := by
    simp only [Machine.atKey,weights,Machine.row,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
      dite_eq_left hk,Option.getD_some]
    rfl
  rw [he,sampleCache]
  rw [(Machine.gatherSpec d' l f g).2.2.2 k hk,combine]
  unfold l
  rw [sum]
  apply congrArg (round (count N d'))
  apply sum_congr rfl
  intro i _
  simp only [address,stream,ite_true]
  by_cases hv : valid N d' i = true <;>
    by_cases h : Fast.slot d' (pair N d' i) = k <;> simp only [hv,h,ite_false,ite_true,sampleZero] <;> rfl

end Scan
end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
