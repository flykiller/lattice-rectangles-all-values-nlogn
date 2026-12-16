import FastLedgerTotal
import FastPrepCopyRun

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
namespace Mirror
open Frame.Copy
variable {xs : α → List ℤ}

/-- The second copy follows the first, which has one length word.
    During the copy that length word doubles as the cursor. -/
structure Job (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) : Prop where
  loc : Located X n (fun x ↦ (xs x).length + 1)
  size : Num (X.before n).env (fun x ↦ (xs x).length)
  room : ∀ x, X.Sound x → n x+1+(xs x).length+(xs x).length ≤ X.space x
  small : Limited (X.before n) xs
  later : ∀ x, X.Sound x → ∀ i, ∀ z, (xs x)[i]? = some z →
    X.data x (n x+1+(xs x).length+i) = z

def src (n : α → ℕ) (xs : α → List ℤ) (y : RunIdx xs) :=
  n y.1+1+(xs y.1).length+y.2.val

variable (h : Job X n xs)
include h
theorem Job.addr : X.Address n := h.loc.address (by intro; exact Nat.succ_pos _)

theorem Job.get :
    Z (cur X n xs).world.env (Frame.Copy.value xs) := by
  have hv : Extends (cur X n xs).world (X.before n) Sigma.fst :=
    earlier h.addr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ lt ↦ Frame.Copy.keep X xs lt)
  have hn := hv.number h.loc.start
  have hi : Num (cur X n xs).world.env (fun y ↦ y.2.val) :=
    readAt hn (hv.number h.size) (fun y ↦ y.2.isLt.le)
      (fun y hy ↦ h.addr y.1 ⟨hy.large,hy.room⟩) (fun _ _ ↦ cursor ..)
  apply Frame.read (n:=src n xs) _ (((hn.add (Num.const 1)).add (hv.number h.size)).add hi)
  · obtain ⟨D,g⟩ := h.small.widths
    exact ⟨D,fun y hy ↦ g y.1 hy _ (List.getElem_mem _)⟩
  · intro y hy
    have hs : X.Sound y.1 := ⟨hy.large,hy.room⟩
    change state X n xs y.1 y.2.val (src n xs y) = _
    rw [state,src,Function.update_of_ne (by omega),Image.outside]
    · exact h.later y.1 hs _ _ (List.getElem?_eq_getElem y.2.isLt)
    · rw [List.length_take]
      omega
  · intro y hy
    have hs : X.Sound y.1 := ⟨hy.large,hy.room⟩
    have hl := h.loc.low _ hs
    have ht := h.room _ hs
    have lt : y.2.val < (xs y.1).length := y.2.isLt
    change base (X.N y.1) ≤ src n xs y ∧ src n xs y < X.space y.1
    unfold src;omega

end Mirror
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
