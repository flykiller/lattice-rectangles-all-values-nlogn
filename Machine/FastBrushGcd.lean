import FastBrushEuclid
import FastLedgerCounterMap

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Euclid
variable {d' r b u v : ℕ} {A B H : α → ℕ}

theorem update (ha : Num W.env A) (hb : Num W.env B) (hr : Num W.env H) :
    Num W.env (fun x ↦ encode (H x) (step (A x,B x))) := by
  have ht := hb.mod ha
  have hd := (hr.mul ha).add hb
  have hz := (hr.mul (ha.mod ht)).add ht
  refine (Num.select (Terms.Flag.equal ha (Num.const 0)).val hd
    (Num.select (Terms.Flag.equal ht (Num.const 0)).val ha hz)).eq ?_
  intro x
  by_cases hu : A x = 0
  · simp [hu,step,encode]
  · by_cases hv : B x % A x = 0 <;> simp [hu,hv,step,encode]

theorem loop (ha : Num W.env A) (hb : Num W.env B) (hr : Num W.env H)
    (hu : ∀ x, A x < H x) (hv : ∀ x, B x < H x) (hn : Num W.env n) :
    Ledger.Group.Counter.Loop W (fun x ↦ H x*H x) n n
      (fun x ↦ word (H x) (A x) (B x)) := by
  refine Ledger.Group.Counter.fixed (hr.mul hr) hn (fun x j _ ↦ short (hu x) (hv x) j)
    ((hr.mul ha).add hb) ?_
  intro β U q i v _ _ hs
  have hi := v.number hr
  have he := (hs.div hi).eq (fun y ↦ (read (hu (q y)) (hv (q y)) (i y)).1)
  have ht := (hs.mod hi).eq (fun y ↦ (read (hu (q y)) (hv (q y)) (i y)).2)
  refine (update he ht hi).eq ?_
  intro y
  simp only [word,state,Function.iterate_succ_apply',Prod.mk.eta]

theorem issue (ha : Num W.env A) (hb : Num W.env B) (hn : Num W.env n)
    (hu : ∀ x, A x < 2^(n x)) :
    Issued W (fun x ↦ Codec.unsigned.pack ((A x).gcd (B x))) (fun x ↦ 2*n x+3) := by
  let R := fun x ↦ A x+B x+1
  have hr : Num W.env R := (ha.add hb).add (Num.const 1)
  have hl (x : α) : A x < R x := by unfold R;omega
  have hv (x : α) : B x < R x := by unfold R;omega
  have he (x : α) : (state (A x) (B x) (n x)).2 = (A x).gcd (B x) :=
    (done ..).trans (TwoPass.euclidEq _ _ _ (hu x))
  refine (loop ha hb hr hl hv hn).map hr (fun x ↦ ?_) ?_
  · rw [← he]
    exact (bound (hl x) (hv x) (n x)).2.le
  · intro β U q v _ hs
    exact (hs.mod (v.number hr)).eq (fun y ↦
      (read (hl (q y)) (hv (q y)) (n (q y))).2.trans (he _))

end Euclid
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
