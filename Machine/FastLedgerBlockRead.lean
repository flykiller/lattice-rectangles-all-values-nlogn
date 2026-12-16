import FastLedgerBlockPlan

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
namespace Block
variable {B : α → Block} {b : Bool}

variable {r : (x : α) → Fin (B x).rows} {i : (x : α) → Fin (B x).cfg.length}

def value (b : Block) (dir : Bool) (r : Fin b.rows) (i : Fin b.cfg.length) :=
  answer b.cfg dir (b.cell r) i

theorem chooseVec {v : α → VecZ} {P : α → Prop} [∀ x, Decidable (P x)]
    (hp : Z W.env (fun x ↦ if P x then 1 else 0))
    (l : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      (∀ y, P (q y)) → V U.env (fun y ↦ v (q y)))
    (r : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      (∀ y, ¬P (q y)) → V U.env (fun y ↦ v (q y))) : V W.env v :=
  Codec.vec.casesOnFlag (v:=v) hp (l (restrictWorld W _) (fun y ↦ y.property))
    (r (restrictWorld W _) (fun y ↦ y.property))

namespace Inputs
variable (h : Inputs W B)
include h

theorem many (hd : Packed W plan B) (hl : ∀ x, 2 < (B x).cfg.length) (dir : Bool)
    (hr : Num W.env (fun x ↦ (r x).val)) (hi : Num W.env (fun x ↦ (i x).val)) :
    V W.env (fun x ↦ (B x).value dir (r x) (i x)) := by
  have hs := Packed.split (e:=tables) (d:=tape.array dummy)
    (z:=fun x ↦ ((B x).cfg,(B x).buffers)) (supply hd hl)
  have he := tabGet (E:=tape) (f:=fun x ↦ (B x).line) (deflt:=dummy) hs.2 r hr
  exact long (S:=fun x ↦ (B x).cfg) (f:=fun x ↦ (B x).cell (r x)) (idx:=i)
    (h.ready hs.1 r hr) dir hl he hi

theorem short (hl : ∀ x, (B x).cfg.length = 2) (dir : Bool)
    (hr : Num W.env (fun x ↦ (r x).val)) (hi : Num W.env (fun x ↦ (i x).val)) :
    V W.env (fun x ↦ (B x).value dir (r x) (i x)) := by
  have atCell (k : ℕ) (hk : k < 2) :
      V W.env (fun x ↦ Tensor.extend ((B x).cell (r x)) k) := by
    have hu : ∀ x, k < (B x).cfg.length := fun x ↦ hk.trans_eq (hl x).symm
    refine (h.cell (q:=id) r (fun x ↦ ⟨k,hu x⟩) ⟨fun _ ↦ rfl,fun a ↦ a⟩ hr
      (Num.const k)).eq ?_
    intro x
    rw [Tensor.extend,dite_eq_left (hu x)]; rfl
  exact pair (S:=fun x ↦ (B x).cfg) (f:=fun x ↦ (B x).cell (r x)) (idx:=i)
    hl dir (atCell 0 (by decide)) (atCell 1 (by decide)) hi

theorem evaluate (hd : Packed W plan B) (dir : Bool)
    (hr : Num W.env (fun x ↦ (r x).val)) (hi : Num W.env (fun x ↦ (i x).val)) :
    V W.env (fun x ↦ (B x).value dir (r x) (i x)) := by
  refine chooseVec (v:=fun x ↦ (B x).value dir (r x) (i x))
    (Codec.testLt (Num.const 2) h.cfg.length) ?_ ?_
  · intro β U q v hl
    exact (h.extend v).many (r:=fun y ↦ r (q y)) (i:=fun y ↦ i (q y))
      (hd.extend v) hl dir (v.number hr) (v.number hi)
  · intro β U q v hl
    refine chooseVec (v:=fun y ↦ (B (q y)).value dir (r (q y)) (i (q y)))
      (Codec.testLt ((h.extend v).cfg.length) (Num.const 2)) ?_ ?_
    · intro γ T l w he
      have e := w.trans v
      exact single (S:=fun z : γ ↦ (B (q (l z))).cfg)
        (f:=fun z ↦ (B (q (l z))).cell (r (q (l z)))) (idx:=fun z ↦ i (q (l z)))
        (fun z ↦ by have := he z;have := h.cfg.pos (q (l z));omega) dir
        (h.cell (fun z ↦ r (q (l z))) (fun z ↦ i (q (l z))) e (e.number hr) (e.number hi))
    · intro γ T l w he
      have e := w.trans v
      exact (h.extend e).short (r:=fun z ↦ r (q (l z))) (i:=fun z ↦ i (q (l z)))
        (fun z ↦ by have := he z;have := hl (l z);omega)
        dir (e.number hr) (e.number hi)
end Inputs
end Block
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
