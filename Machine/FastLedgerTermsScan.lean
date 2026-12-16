import FastLedgerTermsKeys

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
namespace Terms
open Strand
variable {b H I J D A R : α → ℕ} {a' b' d' e' r l : ℕ}
variable {ord wt variableSide : Bool} {u v : α → Digits.Code} {P Q : α → Prop}
namespace Scan
variable {d'' : ℕ} {p' : Pair}

def pair (N d i : ℕ) := Sparse.decode d (key N.sqrt d i)
def valid (N d i : ℕ) := Sparse.keep N.sqrt d (key N.sqrt d i)

theorem mem (hi : i < size N d') (hv : valid N d' i = true) :
    pair N d' i ∈ Sparse.support N.sqrt d' := by
  refine List.mem_map.mpr ⟨key N.sqrt d' i,List.mem_filter.mpr ⟨?_,hv⟩,rfl⟩
  rw [keys]
  exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩

theorem single (hi : i < size N d') (hj : j < size N d')
    (hv : valid N d' i = true) (hu : valid N d' j = true)
    (he : pair N d' i = pair N d' j) : i = j := by
  have h₁ := (Sparse.kept.mp hv).2
  have h₂ := (Sparse.kept.mp hu).2
  have hk := h₁.symm.trans ((congrArg (Sparse.encode d') he).trans h₂)
  have hnd : (Sparse.keys N.sqrt d').Nodup := by
    exact (show [false,true].Nodup by decide).product
      ((List.nodup_range' 1).product (List.nodup_range' 1))
  have il : i < (Sparse.keys N.sqrt d').length := by rw [Sparse.countKeys];exact hi
  have jl : j < (Sparse.keys N.sqrt d').length := by rw [Sparse.countKeys];exact hj
  refine congrArg Fin.val ((hnd.get_inj_iff (i:=⟨i,il⟩) (j:=⟨j,jl⟩)).mp ?_)
  simp only [List.get_eq_getElem,keyAt,hk]

variable {δ : Type} [AddCommMonoid δ]
theorem dropInvalid (l : List α) (test : α → Bool) (f : α → δ) :
    ((l.filter test).map f).sum = (l.map (fun x ↦ if test x then f x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : test a <;> simp [h,ih]

theorem sum (N d : ℕ) (f : Pair → δ) :
    ((Sparse.support N.sqrt d).map f).sum =
      ∑ i ∈ range (size N d), if valid N d i then f (pair N d i) else 0 := by
  rw [Sparse.support,List.map_map,dropInvalid,keys,List.map_ofFn,List.sum_ofFn,
    ← Fin.sum_univ_eq_sum_range]
  rfl

def done (N d k : ℕ) := ∑ i ∈ range k, if valid N d i then 1 else 0

theorem complete (N d : ℕ) : done N d (size N d) = count N d := by
  have he := (sum N d (fun _ ↦ (1:ℕ))).symm
  simpa only [List.map_const',List.sum_replicate,smul_eq_mul,mul_one,done,count] using he

theorem progress (N d k : ℕ) : done N d k ≤ k :=
  (sum_le_sum (g:=fun _ ↦ 1) (fun _ _ ↦ by split <;> omega)).trans_eq (by simp)

end Scan
end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
