import FastLedgerKernelBank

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
namespace Kernel
open Strand
variable {I J D A R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

theorem fetch (g : Tapes.Present W (archive ord wt))
    (he : Num W.env D) (hl : ∀ x, D x < 4*(W.N x).sqrt)
    (hj : Num W.env J) (ht : ∀ x, J x < D x) :
    V W.env (fun x ↦ item ord wt (W.N x) (D x) (J x)) := by
  have r : Packed W Codec.vecList (fun x ↦ row ord wt (W.N x) (D x)) :=
    tabGet (E:=Codec.vecList) (deflt:=#[])
      (f:=fun x (i : Fin (4*(W.N x).sqrt)) ↦ row ord wt (W.N x) i.val)
      g (fun x ↦ ⟨D x,hl x⟩) he
  exact (tabGet (E:=Codec.vec) (deflt:=0)
    (f:=fun x (i : Fin (D x)) ↦ item ord wt (W.N x) (D x) i.val)
    r (fun x ↦ ⟨J x,ht x⟩) hj).view

theorem kernelEq (ord wt : Bool) (he : 1 < e') (hl : e' < 4*N.sqrt) (u : Poles.U e') :
    Machine.kernel (Machine.coeffs N ord wt) u =
      Cached.save (Machine.magnitude N) (coeff ord wt e' (val u)) := by
  have hv : (u : ZMod e').val < e' := valBound (by omega) u
  have hc : Nat.Coprime (u : ZMod e').val e' := valCoprime u
  simp only [Machine.kernel,Machine.coeffs,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left hl,dite_eq_left hv,Option.getD_some,ite_eq_left (And.intro he hc)]
  rfl

theorem read (g : Tapes.Present W (archive ord wt))
    (he : Num W.env D) (hp : ∀ x, 1 < D x) (hl : ∀ x, D x < 4*(W.N x).sqrt)
    (u : ∀ x, Poles.U (D x)) (hu : Num W.env (fun x ↦ val (u x))) :
    Terms.Stored W (fun x ↦ Machine.kernel (Machine.coeffs (W.N x) ord wt) (u x)) := by
  refine ⟨?_,?_⟩
  · have hb := bound (J:=fun x ↦ val (u x)) he ord wt
    have hv := fetch g he hl hu (fun x ↦ valBound (Nat.zero_lt_of_lt (hp x)) (u x))
    apply Terms.Scan.format.eq (u:=fun x ↦ Terms.Scan.sample (Machine.magnitude (W.N x))
      (coeff ord wt (D x) (val (u x)))) ⟨hb,hv⟩
    intro x
    rw [kernelEq ord wt (hp x) (hl x),Terms.Scan.sampleCache]
  · intro x
    rw [kernelEq ord wt (hp x) (hl x)]
    exact Terms.stored _ _

end Kernel
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
