import FastLedgerTermsProduct
import SparseIndices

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

theorem itemEq (xs : List α) (ys : List β) (hi : i < xs.length) (hj : j < ys.length)
    (hl : i*ys.length+j < (xs ×ˢ ys).length) :
    (xs ×ˢ ys)[i*ys.length+j] = (xs[i],ys[j]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.product_cons,Nat.zero_mul,Nat.zero_add]
      rw [List.getElem_append_left (by simpa only [List.length_map] using hj),List.getElem_map]
      rfl
    | succ i =>
      have hh : i*ys.length+j < (xs ×ˢ ys).length := by
        rw [List.length_product,List.length_cons,Nat.succ_mul,Nat.succ_mul] at hl
        rw [List.length_product];omega
      simp only [List.product_cons]
      rw [List.getElem_append_right (by rw [List.length_map,Nat.succ_mul];omega)]
      simp only [List.length_map,List.getElem_cons_succ]
      simp only [show (i+1)*ys.length+j-ys.length = i*ys.length+j by rw [Nat.succ_mul];omega]
      exact ih (by simpa using hi) hh

theorem item (xs : List α) (ys : List β) (hi : i < (xs ×ˢ ys).length) :
    ∃ (hl : i/ys.length < xs.length) (hr : i%ys.length < ys.length),
      (xs ×ˢ ys)[i] = (xs[i/ys.length],ys[i%ys.length]) := by
  have he := hi
  rw [List.length_product] at he
  have hy : 0 < ys.length := Nat.pos_of_mul_pos_left (Nat.zero_le i |>.trans_lt he)
  have hl := (Nat.div_lt_iff_lt_mul hy).mpr he
  have hr := Nat.mod_lt i hy
  have eq := Nat.div_add_mod' i ys.length
  have hg := itemEq xs ys hl hr (by rw [eq]; exact hi)
  simp only [eq] at hg
  exact ⟨hl,hr,hg⟩

def span (K d : ℕ) := (4*K/d)*(2*K)
def key (K d i : ℕ) : Sparse.Key :=
  (decide (i/span K d ≠ 0),1+i%span K d/(2*K),1+i%span K d%(2*K))
def size (N d : ℕ) := 4*N.sqrt*(4*N.sqrt/d)

theorem side (hi : i < [false,true].length) :
    [false,true][i] = decide (i ≠ 0) := by
  have he : i < 2 := hi
  interval_cases i <;> rfl

theorem keyAt (hi : i < (Sparse.keys K d').length) :
    (Sparse.keys K d')[i] = key K d' i := by
  obtain ⟨hl,hr,he⟩ := item [false,true] (List.range' 1 (4*K/d') ×ˢ List.range' 1 (2*K)) hi
  obtain ⟨hx,hy,hv⟩ := item (List.range' 1 (4*K/d')) (List.range' 1 (2*K)) hr
  rw [side hl,hv,List.getElem_range',List.getElem_range'] at he
  simp only [List.length_product,List.length_range',one_mul] at he
  exact he

theorem keys (N d : ℕ) :
    Sparse.keys N.sqrt d = List.ofFn (fun i : Fin (size N d) ↦ key N.sqrt d i.val) := by
  apply List.ext_getElem
  · rw [Sparse.countKeys,List.length_ofFn,size]
  · intro i hi _
    rw [keyAt hi,List.getElem_ofFn]

end Scan
end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
