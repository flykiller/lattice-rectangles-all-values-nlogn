import FastPrepRankValues

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

namespace Ranks
variable {xs : List VecZ} {pick : VecZ → Bool}
variable {src : α → List VecZ} {keep : α → VecZ → Bool}

structure Source (W : World α) (src : α → List VecZ) (keep : α → VecZ → Bool) : Prop where
  length : Num W.env (fun x ↦ (src x).length)
  data : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < (src (q y)).length) →
    V U.env (fun y ↦ point (src (q y)) (i y)) ∧
    Flag U.env (fun y ↦ keep (q y) (point (src (q y)) (i y)))

namespace Source

theorem extend (h : Source W src keep) (v : Extends U W q) :
    Source U (fun y ↦ src (q y)) (fun y ↦ keep (q y)) :=
  ⟨v.number h.length,fun g ↦ h.data (g.trans v)⟩

theorem small (h : Source W src keep) :
    SmallItems W Codec.unsigned (fun x ↦ counts (keep x) (src x)) := by
  obtain ⟨D,t⟩ := (World.realize h.length.val).narrow
  apply SmallItems.ofGet (z := 0)
  refine ⟨D,?_⟩
  intro x hx i hi z hz
  rw [size] at hi
  have ht := Nat.le_of_lt_succ hi
  change z ∈ [((counts (keep x) (src x)).getD i 0:ℤ)] at hz
  rw [List.mem_singleton,read _ ht] at hz
  rw [hz]
  exact World.smallNatLe (t x hx) ((bound ..).trans ht)

theorem stream (h : Source W src keep) :
    Stream W Codec.unsigned 0 (fun x ↦ counts (keep x) (src x)) (fun _ ↦ 1) := by
  refine ⟨(h.length.add (Num.const 1)).eq (fun _ ↦ (size ..).symm),h.small,?_,?_⟩
  · apply (Fields.single (Z.const 0)).writer.eq
    intro x
    rw [read _ (Nat.zero_le _),zero]
    rfl
  · intro β U q i v hi ht g
    have hu : ∀ y, i y < (src (q y)).length := by
      intro y
      have hh := ht y
      rw [size] at hh
      omega
    have hb := (h.data v hi hu).2
    have hg : Num U.env (fun y ↦ (counts (keep (q y)) (src (q y))).getD (i y) 0) := g
    have hd := Num.select hb (hg.add (Num.const 1)) hg
    apply (Fields.single hd.val).writer.eq
    intro y
    rw [read _ (hu y).le,read _ (hu y),next _ (hu y)]
    rfl

theorem rankWriter (h : Source W src keep) :
    Writer W (fun x ↦ Codec.unsigned.arrayWords (counts (keep x) (src x)))
      (fun x ↦ 5*((src x).length+1)+1) := by
  apply (h.stream.writer FixedWidth.unsigned).bound
  intro x _
  rw [size]

end Source
end Ranks
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
