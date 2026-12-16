import FastPrepPackedAxis

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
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

variable {s : Build.Shape} {u : VecZ} {flip slope : Bool}
open Sorting

theorem getOrders {f' : α → VecZ → Bool → γ}
    (ht : Packed W ((e.pair e).plane (y₀,y₀)) (fun x ↦ orders (a' x) (b' x) (f' x)))
    (ha : Num W.env a') (hu : V W.env u')
    (h : ∀ x, u' x ∈ directions (a' x) (b' x)) (flip : Bool) :
    Packed W e (fun x ↦ f' x (u' x) flip) := by
  let i := fun x ↦ ((u' x).1-1).toNat
  have hh (x : α) : i x < b' x+1 ∧ (i x:ℤ)+1 = (u' x).1 ∧ (u' x).2 ∈ axisZ (a' x+1) := by
    have hc := h x
    simp only [directions,Finset.mem_product,Finset.mem_Icc] at hc
    rw [axisZ,Finset.mem_Icc]
    unfold i
    omega
  unfold orders Codec.plane at ht
  have h₁ := ht.tab (hu.re.sub (Z.const 1)).toNat (fun x ↦ (hh x).1)
  have h₂ := h₁.axis (ha.add (Num.const 1)) hu.im (fun x ↦ (hh x).2.2)
  have h₃ : Packed W (e.pair e) (fun x ↦ Line.both (f' x (u' x))) := by
    apply h₂.eq
    intro x
    change Line.both (f' x ((i x:ℤ)+1,(u' x).2)) = _
    rw [(hh x).2.1,Prod.mk.eta]
  cases flip
  · exact h₃.split.1
  · exact h₃.split.2

theorem getStore {f' : ℕ → Build.Shape → γ}
    (ht : Packed W (e.plane y₀) (fun x ↦ store (W.N x) y₀ (f' (W.N x))))
    (h : Grid W z) : Packed W e (fun x ↦ f' (W.N x) (z x)) := by
  have hr (x : α) : (z x).1 < dimCount (W.N x) ∧ (z x).2 < dimCount (W.N x) := by
    have hh := (Finset.mem_filter.mp (h.good x)).1
    simpa only [Finset.mem_product,Finset.mem_range] using hh
  unfold Codec.plane store at ht
  have t := (ht.tab h.x (fun x ↦ (hr x).1)).tab h.y (fun x ↦ (hr x).2)
  apply t.eq
  intro x
  rw [Prod.mk.eta,slot,ite_eq_left (h.allowed x)]

namespace Aux
def Ready (W : World α) := Packed W layout (fun x ↦ all (W.N x))

theorem Ready.extend (r : Ready W) (v : Extends U W q) : Ready U :=
  (Packed.extend r v).eq (fun y ↦ congrArg all (v.size y).symm)

theorem Ready.atGrid (r : Ready W) (h : Grid W z) :
    Packed W page (fun x ↦ data (z x)) :=
  getStore (f' := fun _ ↦ data) (e := page) (y₀ := blank) r h

theorem Ready.direction (r : Ready W) (h : Grid W z) :
    Packed W seq (fun x ↦ (job (z x) 0).table true false) :=
  (r.atGrid h).split.1

theorem Ready.points (r : Ready W) (h : Grid W z) (hu : V W.env u')
    (hs : ∀ x, u' x ∈ directions (2^(z x).1) (2^(z x).2)) (flip : Bool) :
    Packed W seq (fun x ↦ (job (z x) (u' x)).table false flip) :=
  getOrders (f' := fun x u p ↦ (job (z x) u).table false p) (e := seq) (y₀ := #[])
    (b' := fun x ↦ 2^(z x).2) (r.atGrid h).split.2 h.a hu hs flip

end Aux
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
