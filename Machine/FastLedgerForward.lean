import FastLedgerStageInput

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
variable {F : α → LineData} {u v : α → Digits.Code}

theorem stageRun {a p' : α → ℕ} {f : α → ℕ → Digits.Code} (hd : UnitAt W p)
    (ht : UnitAt W (fun x ↦ t x + Blue.margin (p x) (a x)))
    (roots : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      Codec.vec.ArrayView U (fun y ↦ twiddle (p (q y)) (p' (q y))
        (t (q y) + Blue.margin (p (q y)) (a (q y)))))
    (src : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < 2^p (q y)) → V U.env (fun y ↦
        (f (q y) (i y)).eval (t (q y) + Blue.margin (p (q y)) (a (q y))))) :
    Access W (fun x ↦ stage (p x) (p' x) (a x) (t x) (f x)) := by
  refine regular hd.num hd.short ht.unit ?_ ?_ (fun _ _ ↦ normTwiddle ..)
  · intro β U q i v hi hl
    exact stageIn (p:=fun y ↦ p (q y)) (p':=fun y ↦ p' (q y)) (a:=fun y ↦ a (q y))
      (t:=fun y ↦ t (q y)) (f:=fun y ↦ f (q y)) hl (src v hi hl)
  · intro β U q i v hi hl
    exact readAt (roots v) (hi.mod (v.number hd.power))

theorem restrictWorld (W : World α) (b : α → Prop) :
    Extends (W.restrict b) W Subtype.val := ⟨fun _ ↦ rfl,fun a ↦ a⟩

namespace ReadyLine
variable (h : ReadyLine W F)
include h

theorem padded (hi : Num W.env n) :
    V W.env (fun x ↦ ((F x).input (n x)).eval (F x).cfg.xBits) := by
  refine Codec.vec.casesOnFlag (v:=fun x ↦ ((F x).input (n x)).eval (F x).cfg.xBits)
    (Codec.testLt hi h.setup.length) ?_ ?_
  · have v := restrictWorld W (fun x ↦ n x < (F x).cfg.length)
    exact (h.extend v).firstDigit (v.number hi) (fun y ↦ y.property)
  · refine (V.const (0,0)).eq ?_
    intro y
    simp only [LineData.input,Blue.inputCode,ite_eq_right y.property,Digits.num,
      Nat.cast_zero,zero_mul]

theorem first : Access W (fun x ↦ (F x).first) :=
  stageRun (a:=fun x ↦ (F x).cfg.amp) (p':=fun _ ↦ 1) (t:=fun x ↦ (F x).cfg.G)
    (f:=fun x ↦ (F x).input) h.setup.level h.setup.xBits
    (fun v ↦ (h.phases.extend v).view.1) (fun v hi _ ↦ (h.extend v).padded hi)

theorem second : Access W (fun x ↦ (F x).second) := by
  refine stageRun (a:=fun _ ↦ 0) (p':=fun _ ↦ 1) (t:=fun x ↦ (F x).cfg.G)
    (f:=fun x ↦ Blue.chirpCode (F x).cfg.length) h.setup.level h.setup.yBits
    (fun v ↦ (h.phases.extend v).view.2.1) ?_
  intro β U q i v hi hl
  have ha : Codec.vec.ArrayView U (fun y ↦ (F (q y)).cfg.kernel) :=
    (h.phases.extend v).view.2.2.2.2.2
  refine (readAt ha hi).eq ?_
  intro y
  rw [Spec.kernel,ZTransform.loadFn _ (show i y < (F (q y)).cfg.L from hl y)]
  rfl

end ReadyLine
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
