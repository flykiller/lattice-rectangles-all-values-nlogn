import FastLedgerLeast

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
namespace Factors

def column (l : ℕ) := Array.ofFn fun i : Fin l ↦ least i.val
def basic := (Codec.unsigned.array 0).via column
def firstCost (l : ℕ) := (2*l+5)*l+1

theorem measure : Measured basic :=
  Measured.via (Measured.array FixedWidth.unsigned.measured 0) column

theorem length (l : ℕ) : (basic.pack l).length = 2*l+1 := by
  change (Codec.unsigned.arrayWords (column l)).length = _
  rw [FixedWidth.unsigned.length,column,Array.size_ofFn]
  omega

theorem word (h : Num W.env n) (hl : ∀ x, n x < p x) :
    Issued W (fun x ↦ Codec.unsigned.pack (least (n x))) (fun x ↦ 2*p x+2) := by
  have hw := loop h
  constructor
  · apply (hw.writer.emit.eq (ys:=fun x ↦ Codec.unsigned.pack (least (n x))) ?_).bound
    · intro x _
      have h₁ := stop (n x)
      have h₂ := le (n x)
      have h₃ := hl x
      rw [OneLoop.time]
      omega
    · intro x
      rw [stop]
      rfl
  · obtain ⟨d,hd⟩ := Strand.Estimate.size (h.add (Num.const 2))
    refine ⟨d,fun x hx ↦ Enclosed.single (z:=((least (n x)):ℤ)) ?_ ?_⟩
    · rw [Int.natAbs_natCast]
      exact (le _).trans (hd _ hx)
    · exact Nat.one_le_pow _ _ (by decide)

theorem build (hn : Num W.env n) :
    Issued W (fun x ↦ basic.pack (n x)) (fun x ↦ firstCost (n x)) := by
  refine Issued.tabulate (E:=Codec.unsigned) (f:=fun x (i : Fin (n x)) ↦ least i.val)
    (t:=fun x ↦ 2*n x+2) FixedWidth.unsigned.measured hn ?_
  intro β U q i v hi hl
  exact word hi hl

theorem extract (h : Packed W basic n) (hi : Num W.env p) (hl : ∀ x, p x < n x) :
    Num W.env (fun x ↦ least (p x)) := by
  have hv : Codec.unsigned.ArrayView W (fun x ↦ column (n x)) := h.view
  have hu : Num W.env (fun x ↦ (column (n x)).getD (p x) 0) := hv.getD hi 0
  refine hu.eq ?_
  intro x
  simp only [column,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (hl x),
    Option.getD_some]

theorem primeTest (h : Packed W basic n) (hi : Num W.env p) (hl : ∀ x, p x < n x) :
    Z W.env (fun x ↦ if (p x).Prime then 1 else 0) := by
  refine ((extract h hi hl).val.equal hi.val).eq ?_
  intro x
  have he : least (p x) = p x ↔ (p x).Prime := by
    rw [Nat.prime_def_minFac,least]
    by_cases h : p x = 1
    · omega
    · have := (Nat.minFac_prime h).two_le
      omega
  simp only [Int.ofNat_inj,he]

end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
