import FastPrepPageGrid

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

variable {f' : ℕ → Build.Shape → γ} {c' : ℕ → ℕ}

def Produce (e : Codec γ) (f' : ℕ → Build.Shape → γ) (c' : ℕ → ℕ) :=
  ∀ {α : Type} {W : World α} {z : α → Build.Shape}, Grid W z →
    Emits W (fun x ↦ e.pack (f' (W.N x) (z x))) (fun x ↦ c' (W.N x))

theorem writeSlot (step : Produce e f' c') (empty : ∀ {α : Type} (W : World α),
    Fields W (fun _ ↦ e.pack y₀)) (cost : ∀ N, 1 ≤ c' N)
    (hn : Num W.env W.N) (hi : Num W.env i') (hj : Num W.env j')
    (hi' : ∀ x, i' x < dimCount (W.N x)) (hj' : ∀ x, j' x < dimCount (W.N x)) :
    Emits W (fun x ↦ e.pack (slot (W.N x) y₀ (f' (W.N x)) (i' x,j' x)))
      (fun x ↦ c' (W.N x)+1) := by
  have ha := powerAt hi hi'
  have hb := powerAt hj hj'
  have hh := Sorting.natLe ((ha.add (Num.const 1)).mul (hb.add (Num.const 1))) (limitAt hn)
  have ht : Z W.env (fun x ↦ if admitted (W.N x) (i' x,j' x) then 1 else 0) := by
    apply Z.eq hh
    intro x
    simp only [decide_eq_true_eq,admitted]
  apply Emits.cases (b := fun x ↦ admitted (W.N x) (i' x,j' x)) ht
  · intro β U q v h
    have hg : Grid U (fun y ↦ (i' (q y),j' (q y))) :=
      ⟨(v.number hn).eq (fun _ ↦ (v.size _).symm),v.number hi,v.number hj,
        v.number ha,v.number hb,fun y ↦ by
          rw [v.size]; exact member (hi' _) (hj' _) (h y)⟩
    refine ((step hg).eq ?_).bound ?_
    · intro y
      rw [slot,ite_eq_left (h y),v.size]
    · intro y _
      rw [v.size]
  · intro β U q _ h
    refine ((empty U).writer.emit.eq ?_).bound (fun y _ ↦ cost _)
    intro y
    rw [slot,ite_eq_right (h y)]

theorem writeStore (step : Produce e f' c') (empty : ∀ {α : Type} (W : World α),
    Fields W (fun _ ↦ e.pack y₀)) (cost : ∀ N, 1 ≤ c' N) (hm : Measured e)
    (hn : Num W.env W.N) :
    Emits W (fun x ↦ (e.plane y₀).pack (store (W.N x) y₀ (f' (W.N x))))
      (fun x ↦ shapeTime (W.N x) (c' (W.N x))) := by
  have h := dimAt hn
  unfold store shapeTime
  apply Emits.tabulate (Measured.array hm y₀) h
  intro β U q i v hi hi'
  apply Emits.tabulate hm (v.number h)
  intro δ V' r j u hj hj'
  have t := u.trans v
  have hn' := (t.number hn).eq (m := V'.N) (fun _ ↦ (t.size _).symm)
  have hh := writeSlot step empty cost hn' (u.number hi) hj
    (fun x ↦ by rw [t.size]; exact hi' _) (fun x ↦ by rw [t.size]; exact hj' _)
  refine (hh.eq ?_).bound ?_
  · intro x
    rw [t.size]
  · intro x _
    rw [t.size]

end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
