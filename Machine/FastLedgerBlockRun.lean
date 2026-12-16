import FastLedgerBlockRead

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

def budget (b : Block) (P : ℕ) :=
  107*b.cfg.length*P + 215*(b.rows*b.cfg.length)*axisLoad b.cfg.length + 1

theorem upper (b : Block) (hp : 0 < b.cfg.length) (hr : 0 < b.rows) :
    b.count ≤ 177*(b.rows*b.cfg.length) := by
  have hu := room hp hr
  have he := Nat.mul_pos hr hp
  rw [count,present]
  split <;> simp only [one_mul,zero_mul] <;> omega

theorem work (b : Block) (hr : 0 < b.rows) (P : ℕ) : b.fee P ≤ b.budget P := by
  rw [fee,present,budget]
  split
  · next h =>
    have h' : 1 < b.cfg.length := by omega
    have hu := time (P:=P) h' hr
    have he : 0 < b.rows*b.cfg.length*axisLoad b.cfg.length :=
      Nat.mul_pos (Nat.mul_pos hr (by omega)) (by rw [axisLoad,ite_eq_right (by omega)];omega)
    rw [mul_one]
    nlinarith only [hu,he]
  · rw [mul_zero];omega

theorem Inputs.run (h : Inputs W B) :
    Writer W (fun x ↦ plan.pack (B x)) (fun x ↦ (B x).budget (precision (W.N x))) ∧
    Limited W (fun x ↦ plan.pack (B x)) ∧
    (∀ x, (plan.pack (B x)).length ≤ 177*((B x).rows*(B x).cfg.length)) ∧
    (∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      Packed U plan (fun y ↦ B (q y)) → ∀ (dir : Bool)
        (r : (y : β) → Fin (B (q y)).rows) (i : (y : β) → Fin (B (q y)).cfg.length),
        Num U.env (fun y ↦ (r y).val) → Num U.env (fun y ↦ (i y).val) →
        V U.env (fun y ↦ axisPass (B (q y)).cfg.length dir (B (q y)).cfg.bits
          (B (q y)).cfg.amp ((B (q y)).cell (r y)) (i y))) :=
  ⟨(h.prepare.writer (h.countNum.eq fun _ ↦ (countPlan _).symm)).bound
    (fun x _ ↦ work _ (h.pos x) _),h.prepare.small,fun x ↦
    (countPlan _).trans_le (upper _ (h.cfg.pos x) (h.pos x)),
    fun v hd dir r i ↦ (h.extend v).evaluate (r:=r) (i:=i) hd dir⟩

end Block
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
