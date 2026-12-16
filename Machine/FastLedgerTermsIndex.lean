import FastLedgerTermsScan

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

variable {x' y' : α → Sparse.Key}

structure Index (W : World α) (x' : α → Sparse.Key) : Prop where
  side : Flag W (fun x ↦ (x' x).1 = true)
  fst : Num W.env (fun x ↦ (x' x).2.1)
  snd : Num W.env (fun x ↦ (x' x).2.2)

theorem amount (h : Cook.Inputs W) (hd : Num W.env D) :
    Num W.env (fun x ↦ size (W.N x) (D x)) := by
  have hc := (Num.const 4).mul h.root
  exact hc.mul (hc.div hd)

theorem keyIndex (h : Cook.Inputs W) (hd : Num W.env D) (hi : Num W.env I) :
    Index W (fun x ↦ key (W.N x).sqrt (D x) (I x)) := by
  have hu := (Num.const 2).mul h.root
  have hl := (((Num.const 4).mul h.root).div hd).mul hu
  refine ⟨?_,(Num.const 1).add ((hi.mod hl).div hu),(Num.const 1).add ((hi.mod hl).mod hu)⟩
  exact (Flag.equal (hi.div hl) (Num.const 0)).opposite.eq (fun x ↦ by
    exact ⟨fun he ↦ decide_eq_true he,fun he ↦ of_decide_eq_true he⟩)

theorem Index.decode (h : Index W x') (hd : Num W.env D) :
    Num W.env (fun x ↦ (Sparse.decode (D x) (x' x)).1) ∧
    Num W.env (fun x ↦ (Sparse.decode (D x) (x' x)).2) := by
  have m := h.fst.mul hd
  refine ⟨(Num.select h.side.val (m.sub h.snd) m).eq ?_,h.snd.eq ?_⟩ <;>
    intro x <;> unfold Sparse.decode <;> split <;> rfl

theorem encoded {pairs : α → Pair} (hd : Num W.env D)
    (ha : Num W.env (fun x ↦ (pairs x).1)) (hb : Num W.env (fun x ↦ (pairs x).2)) :
    Index W (fun x ↦ Sparse.encode (D x) (pairs x)) := by
  have hv := Flag.divides hd ha
  refine ⟨hv.opposite.eq ?_,(Num.select hv.val (ha.div hd) ((ha.add hb).div hd)).eq ?_,hb.eq ?_⟩
  · intro x
    rw [Sparse.encode]
    split <;> simp_all only [not_true_eq_false, Bool.false_eq_true, not_false_eq_true]
  · intro x; unfold Sparse.encode; split <;> rfl
  · intro x; unfold Sparse.encode; split <;> rfl

theorem Index.equal (h : Index W x') (g : Index W y') : Flag W (fun x ↦ x' x = y' x) := by
  have he := (h.side.both g.side).either (h.side.opposite.both g.side.opposite)
  apply (he.both ((Flag.equal h.fst g.fst).both (Flag.equal h.snd g.snd))).eq
  intro x
  rcases x' x with ⟨u,i,j⟩
  rcases y' x with ⟨v,l,k⟩
  cases u <;> cases v <;> simp

theorem Index.keep (h : Index W x') (g : Cook.Inputs W) (hd : Num W.env D) :
    Flag W (fun x ↦ Sparse.keep (W.N x).sqrt (D x) (x' x) = true) := by
  obtain ⟨ha,hb⟩ := h.decode hd
  have he := (encoded (pairs:=fun x ↦ Sparse.decode (D x) (x' x)) hd ha hb).equal h
  have hv := (Flag.divides hd ha).either (Flag.divides hd (ha.add hb))
  have hl := Flag.le ha (((Num.const 2).mul g.root).sub (Num.const 1))
  apply ((Flag.lt (Num.const 0) hb).both ((Flag.lt hb ha).both (hl.both (hv.both he)))).eq
  intro x
  simp only [Sparse.keep,decide_eq_true_eq]

theorem test (h : Cook.Inputs W) (hd : Num W.env D) (hi : Num W.env I) :
    Flag W (fun x ↦ valid (W.N x) (D x) (I x) = true) := (keyIndex h hd hi).keep h hd

end Scan
end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
