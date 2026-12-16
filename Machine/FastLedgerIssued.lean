import FastLedgerLengths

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

variable {xs ys : α → List ℤ} {r : α → ℕ} {F : Codec γ} {f : α → γ}

/-- A sequence of output words with its time and word-width certificates. -/
structure Issued (W : World α) (xs : α → List ℤ) (t : α → ℕ) : Prop where
  emit : Emits W xs t
  small : Limited W xs

namespace Issued

theorem writer (h : Issued W xs t) (hx : Num W.env (fun x ↦ (xs x).length)) :
    Writer W xs t := ⟨hx,fun v l ↦ h.emit.put v l (h.small.move v.size)⟩

theorem extend (h : Issued W xs t) (v : Extends U W q) :
    Issued U (fun y ↦ xs (q y)) (fun y ↦ t (q y)) :=
  ⟨h.emit.extend v,h.small.move v.size⟩

theorem bound (h : Issued W xs t) (g : ∀ x, 2^32 ≤ W.N x → t x ≤ r x) :
    Issued W xs r := ⟨h.emit.bound g,h.small⟩

theorem eq (h : Issued W xs t) (g : ∀ x, xs x = ys x) :
    Issued W ys t := (funext g) ▸ h

/-- Abstract prefix for transporting unconditional width bounds. Actual
    emission below uses the real address chosen by the enclosing program. -/
def prefixAt (W : World α) (xs : α → List ℤ) : World α where
  N := W.N
  loaded x m M := W.loaded x m M ∧ (9 < m ∧ M 9 = ((W.N x:ℤ):Word _)) ∧
    ∀ i (z : ℤ), (xs x)[i]? = some z → W.N x+20+i < m ∧ M (W.N x+20+i) = (z:Word _)
  keep hk h e := by
    refine ⟨W.keep hk h.1 e,⟨h.2.1.1,(e 9 le_rfl (Or.inl (by omega))).trans h.2.1.2⟩,?_⟩
    intro i z he
    exact ⟨(h.2.2 i z he).1,(e _ (by omega) (Or.inr (by omega))).trans (h.2.2 i z he).2⟩

theorem input (W : World α) (xs : α → List ℤ) :
    Num (prefixAt W xs).env W.N := by
  apply Field.num (n:=fun _ ↦ 9) _ (Num.const _)
  refine ⟨⟨1,fun x _ ↦ TransferWidth.smallNat ?_⟩,fun _ _ _ _ h ↦ h.2.1⟩
  rw [Nat.one_mul]
  exact (Nat.le_add_right (W.N x) 2).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem received (h : Limited W (fun x ↦ F.pack (f x))) :
    Packed (prefixAt W (fun x ↦ F.pack (f x))) F f :=
  ⟨_,(input W _).add (Num.const 20),h.widths,fun _ _ _ _ g ↦ g.2.2⟩

theorem next (h : Issued W (fun x ↦ F.pack (f x)) t) (m : Measured F)
    (step : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      Packed U F (fun y ↦ f (q y)) → Issued U (fun y ↦ ys (q y)) (fun y ↦ r (q y))) :
    Issued W (fun x ↦ World.join (F.pack (f x)) (ys x)) (fun x ↦ t x+r x+1) := by
  refine ⟨h.emit.joinPacked m (fun v g ↦ (step v g).emit),Spectrum.mergeBound h.small ?_⟩
  have v : Extends (prefixAt W (fun x ↦ F.pack (f x))) W id :=
    ⟨fun _ ↦ rfl,fun a ↦ a.1⟩
  exact (step v (received h.small)).small

end Issued
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
