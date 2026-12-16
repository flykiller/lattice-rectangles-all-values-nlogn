import FastReadDirectory

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Directory
open Calc RegularCount
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt Radial.points

variable {D : ℕ}

theorem argument {t : Args D → ℕ} (hi : i < 13)
    (bound : ∀ x, t x ≤ 2^(2*precision x.N))
    (data : ∀ x {m w : ℕ} {M : Mem w}, Input x m M → M i = (t x:Word w)) :
    Num (context D).env t := by
  apply Field.num (n:=fun _ ↦ i) _ (Num.const _)
  refine ⟨⟨2,fun x _ ↦ TransferWidth.smallNat (bound x)⟩,?_⟩
  intro x m w M h
  change Input x m M at h
  exact ⟨hi.trans_le h.room,(data x h).trans (Int.cast_natCast _).symm⟩

theorem sizeArg (D : ℕ) : Num (context D).env Args.N :=
  argument (i:=9) (by decide) (fun x ↦ (limits x).1) (fun _ _ _ _ h ↦ h.size)

theorem sampleArg (D : ℕ) : Num (context D).env Args.s :=
  argument (i:=10) (by decide) (fun x ↦ (limits x).2.1) (fun _ _ _ _ h ↦ h.sample)

theorem leftArg (D : ℕ) : Num (context D).env Args.l :=
  argument (i:=11) (by decide) (fun x ↦ (limits x).2.2.1) (fun _ _ _ _ h ↦ h.start)

theorem rightArg (D : ℕ) : Num (context D).env Args.r :=
  argument (i:=12) (by decide) (fun x ↦ (limits x).2.2.2) (fun _ _ _ _ h ↦ h.stop)

theorem memory (D : ℕ) : (context D).Span (fun x ↦ divisionSpace x.N)
    (fun x ↦ words x.N) := by
  refine ⟨((Num.const 3).mul (sizeArg D)).add (Num.const 2),⟨D,fun x _ ↦ x.bounded⟩,?_⟩
  intro x m w M h
  exact (show Input x m M from h).data

theorem image (D : ℕ) : layout.view (context D) Args.N := layout.load (memory D)

theorem base (D : ℕ) : common.view (context D) Args.N := (image D).1

theorem selected (D : ℕ) (w p : Bool) : (byMode w p).view (context D) Args.N :=
  Codec.mode (d:=byMode w) (Codec.mode (d:=fun b ↦ Codec.modes (byMode b)) (image D).2 w) p

theorem sizes (D : ℕ) : Codec.Sizes (context D) Args.N Args.s :=
  Codec.headerSizes (base D).1.1 (sampleArg D)

theorem seeds (D : ℕ) (w p : Bool) : Calc.Seeds (context D).env Args.N w p :=
  Codec.seeds (base D).1.2 (selected D w p).1

theorem points (D : ℕ) : Codec.points.view (context D) (fun x ↦ Radial.points x.N) :=
  (base D).2.1

theorem rows (D : ℕ) : Codec.rowTables.view (context D) (fun x ↦ queryRows x.N) :=
  (base D).2.2

theorem tree (D : ℕ) (w p : Bool) :
    Codec.LevelView (context D) (fun x ↦ queryTree w p x.N) :=
  Codec.unpack (selected D w p).2

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
