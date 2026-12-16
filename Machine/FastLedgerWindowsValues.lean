import FastLedgerWindowsDivider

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
namespace Windows
open Strand
variable {b H I J : α → ℕ} {a' b' d' e' r l : ℕ}
open Cook.Weights WindowDigits

def piece (N b a i : ℕ) : ℤ :=
  if a ≤ N.sqrt+i then (WindowDigits.clipped N b).getD i 0 else 0

def raw (N b a : ℕ) := ∑ i ∈ range N.sqrt, piece N b a i

theorem upper (h : Cook.Inputs W) (hb : UnitAt W b) :
    Params W (fun x ↦ outputBits (W.N x) (b x)) := by
  have hd : UnitAt W (fun x ↦ precision (W.N x)) :=
    ⟨h.digits,Scale.unitOfLinear (a:=precision) h.digits BSize.Linear.bit⟩
  exact ⟨h,(hb.add hd).add (UnitAt.fixed 6)⟩

def slab (N b : ℕ) := entry N (outputBits N b)

theorem clip (hb : UnitAt W b) (g : Packed W entryCode (fun x ↦ slab (W.N x) (b x)))
    (hi : Num W.env I) (ht : ∀ x, I x < (W.N x).sqrt) :
    Z W.env (fun x ↦ (WindowDigits.clipped (W.N x) (b x)).getD (I x) 0) := by
  have t : Z W.env (fun x ↦ Windows.divisor (W.N x) (outputBits (W.N x) (b x))) := (Packed.split g).2.view
  have v := diagonal (H:=fun x ↦ outputBits (W.N x) (b x)) (Packed.split g).1 hi ht
  have u := hb.unit.val
  apply (zmax (Z.const 0) (zmin u ((v.mul u).round t))).eq
  intro x
  rw [clipEq _ (ht x)]
  simp [WindowDigits.build,Array.getD_eq_getD_getElem?,ht x,atTrace,Windows.divisor]

theorem accumulate (h : Cook.Inputs W) (hb : UnitAt W b)
    (g : Packed W entryCode (fun x ↦ slab (W.N x) (b x))) (ha : Num W.env J) :
    Issued W (fun x ↦ Codec.signed.pack (raw (W.N x) (b x) (J x)))
      (fun x ↦ 2*(W.N x).sqrt+3) := by
  apply gather (f:=fun x ↦ piece (W.N x) (b x) (J x)) h.root hb.power
  · intro x i hi
    rw [piece]
    split
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using mem_Icc.mp (clipBound (b x) hi)
    · exact ⟨le_rfl,by positivity⟩
  · intro β U q i v hi hl
    have r : Packed U entryCode (fun y ↦ slab (U.N y) (b (q y))) :=
      (g.extend v).eq (fun y ↦ by rw [v.size])
    have hv := clip (hb.extend v) r hi (fun y ↦ by rw [v.size]; exact hl y)
    have ht := Codec.testLt (v.number ha) (((v.number h.root).add hi).add (Num.const 1))
    exact (Z.select ht hv (Z.const 0)).eq (fun y ↦ by rw [v.size];simp only [piece,Nat.lt_succ_iff])

end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
