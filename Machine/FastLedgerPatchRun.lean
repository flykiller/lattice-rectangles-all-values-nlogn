import FastLedgerPatchReverse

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
variable {f g : ℕ → ℕ} {a' : α → ℕ → ℕ}

theorem bounded (hp : Num W.env p) (hn : Num W.env n) :
    ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ n x,
      Enclosed (2^(c*precision (W.N x))) (code.pack (valueAt (p x) (n x) (a' x) i)) := by
  obtain ⟨r,hr⟩ := Strand.Estimate.size hp
  obtain ⟨s,hs⟩ := Strand.Estimate.size hn
  obtain ⟨c,hc⟩ := BSize.cost (BSize.Linear.bit.mul r).power (BSize.Linear.bit.mul s).power
  refine ⟨c,fun x hx i hi ↦ Enclosed.up ?_ (hc _ hx)⟩
  apply Enclosed.tab (d:=Codec.unsigned)
    (f:=fun j : Fin (p x) ↦ reverse (n x) (a' x) i j.val) _ (hr x hx)
  intro j
  refine Enclosed.single (z:=((reverse (n x) (a' x) i j.val):ℤ)) ?_ (Nat.one_le_pow _ _ (by decide))
  rw [Int.natAbs_natCast]
  exact (upper hi _ _).trans (hs _ hx)

def cost (m n : ℕ) := fee (4*m+1) n

theorem generate (hp : Num W.env p) (hn : Num W.env n)
    (hf : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) → Num U.env (fun y ↦ a' (q y) (i y)))
    (hl : ∀ x, ∀ i < n x, a' x i < p x) :
    Issued W (fun x ↦ output.pack (result (p x) (n x) (a' x))) (fun x ↦ cost (p x) (n x)) := by
  let A := fun x ↦ valueAt (p x) (n x) (a' x)
  have h : Plan W code n A := by
    refine ⟨hn,fun x i _ ↦ (len ..).trans (len ..).symm,bounded hp hn,?_⟩
    intro β U q i v hi he _
    have hj := hf v hi he
    refine ⟨_,_,((v.number hp).add hj).add (Num.const 1),hi.val,fun y ↦ ?_⟩
    exact atIndex (hl _ _ (he y)) (i y)
  apply h.issue (t:=fun x ↦ 4*p x+1)
  have hw := Issued.tabulate (E:=Codec.unsigned)
    (f:=fun x (_ : Fin (p x)) ↦ n x) (t:=fun _ ↦ 1) FixedWidth.unsigned.measured hp
    (fun v _ _ ↦ ⟨(Fields.single (v.number hn).val).writer.emit,
      smallNatWord (v.number hn) (fun _ ↦ le_rfl)⟩)
  exact hw.writer (((hp.add hp).add (Num.const 1)).eq (fun x ↦ (len (p x) (fun _ ↦ n x)).symm))

end Patch
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
