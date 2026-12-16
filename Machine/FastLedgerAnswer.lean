import FastLedgerTriplet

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
open Line.ZTransform
namespace Strand
open Spectrum
variable {S : α → Spec}

def makeLine (s : Spec) (f : Fin s.length → VecZ) : LineData :=
  ⟨s,Tensor.extend f⟩

def answer (s : Spec) (b : Bool) (f : Fin s.length → VecZ) (i : Fin s.length) :=
  axisPass s.length b s.bits s.amp f i

variable {b : Bool} {f : (x : α) → Fin (S x).length → VecZ}
variable {idx : (x : α) → Fin (S x).length}

theorem position (h : Given W S) (b : Bool)
    (hi : Num W.env (fun x ↦ (idx x).val)) :
    Num W.env (fun x ↦ frequency b (idx x)) ∧ ∀ x, frequency b (idx x) < (S x).length := by
  cases b
  · exact ⟨hi,fun x ↦ (idx x).isLt⟩
  · exact ⟨(h.length.sub hi).mod h.length,fun x ↦ Nat.mod_lt _ (h.pos x)⟩

theorem single (hn : ∀ x, (S x).length = 1) (b : Bool)
    (hf : V W.env (fun x ↦ f x (idx x))) :
    V W.env (fun x ↦ answer (S x) b (f x) (idx x)) := by
  exact hf.eq fun x ↦ by rw [answer,axisPass,ite_eq_left (hn x)]

theorem pair (hn : ∀ x, (S x).length = 2) (b : Bool)
    (hf : V W.env (fun x ↦ Tensor.extend (f x) 0))
    (hg : V W.env (fun x ↦ Tensor.extend (f x) 1))
    (hi : Num W.env (fun x ↦ (idx x).val)) :
    V W.env (fun x ↦ answer (S x) b (f x) (idx x)) := by
  have hh : V W.env (fun x ↦ Tensor.extend (f x) 0-Tensor.extend (f x) 1) :=
    ⟨hf.re.sub hg.re,hf.im.sub hg.im⟩
  have ht : Z W.env (fun x ↦ if (idx x).val = 0 then 1 else 0) :=
    (hi.val.equal (Z.const 0)).eq (by simp)
  refine (V.select ht (hf.add hg) hh).eq ?_
  intro x
  rw [answer,axisPass,ite_eq_right (show (S x).length ≠ 1 by rw [hn];decide),ite_eq_left (hn x)]
  rfl

theorem long (h : ReadyLine W (fun x ↦ makeLine (S x) (f x))) (b : Bool)
    (hn : ∀ x, 2 < (S x).length)
    (data : Packed W tape (fun x ↦ makeLine (S x) (f x)))
    (hi : Num W.env (fun x ↦ (idx x).val)) :
    V W.env (fun x ↦ answer (S x) b (f x) (idx x)) := by
  obtain ⟨hu,hv⟩ := position (S:=S) (idx:=idx) h.setup b hi
  refine (h.final (result data) hu hv).eq ?_
  intro x
  have := hn x
  rw [answer,axisPass,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact (LineData.final (makeLine (S x) (f x)) (hv x)).symm

end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
