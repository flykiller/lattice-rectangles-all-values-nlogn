import FastPrepNodeOpen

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


namespace Node
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {d' e' i' j' s' m' l' r' a' b' c' : α → ℕ} {k' : ℕ}
variable {C' : α → ChartZ}

open Level
variable {h j : α → Level.Header} {T : α → Box.Store} {N s d : α → ℕ}
variable {a : α → Level.Plan} {u : α → Box.Store}
theorem collect  {a b : α → Level.Header} {C : α → ChartZ}
    {T : α → Box.Store} (g : Codec.Sizes W N s) (hd : Num W.env d) (c : Chart W.env C)
    (t : Codec.boxes.view W T) (h : Codec.header.view W a) (j : Codec.header.view W b)
    (k q : ℕ) :
    let cc := fun x ↦ oriented (N x) (s x) (d x) (C x)
    let u := fun x ↦ locate (N x) (s x) (d x) (T x) (C x) (a x) (b x)
    let z := fun x ↦ (pick (N x) (s x) (d x) (C x) (a x) (b x)).address
    Chart W.env cc ∧ Planes W.env k q (fun x ↦ (collectAxes q k (z x) (u x)).data) ∧
    Codec.tips.view W (fun x ↦ (corners (cc x) (z x) (u x)).data) := by
  obtain ⟨hc,hh,hu⟩ := locateView g hd c t h j
  exact ⟨hc,Route.axes hu hh k q,Route.cornersView hc hu hh⟩

def nearAt (N s d k q : ℕ) (u : Box.Store) (a : Level.Plan) :=
  (packNear q k (Level.gather N u s d a).data).data

theorem boxEq (N s d k q : ℕ) (u : Box.Store) (c : ChartZ) (a b : Level.Header) :
    let v := locate N s d u c a b
    let h := (pick N s d c a b).address
    let cc := oriented N s d c
    nearAt N s d k q u (.box c a b) =
      .box cc (collectAxes q k h v).data (corners cc h v).data := rfl

theorem nearView (g : Codec.Sizes W N s) (hd : Num W.env d) (t : Codec.boxes.view W u)
    (z : Codec.plan.view W a) (k q : ℕ) :
    Route.Near W k q (fun x ↦ nearAt (N x) (s x) (d x) k q (u x) (a x)) := by
  obtain ⟨b,v,c,h,j,he,hb,hv,hc,hh,hj⟩ := Codec.planCases z
  let cc := fun x ↦ oriented (N x) (s x) (d x) (c x)
  let m := fun x ↦ locate (N x) (s x) (d x) (u x) (c x) (h x) (j x)
  let r := fun x ↦ (pick (N x) (s x) (d x) (c x) (h x) (j x)).address
  let y := fun x ↦ (corners (cc x) (r x) (m x)).data
  obtain ⟨hc',hf,ht⟩ := collect g hd hc t hh hj k q
  refine ⟨b,cc,fun x ↦ (collectAxes q k (r x) (m x)).data,fun x ↦ if b x then y x else v x,
    ?_,hb,hc',hf,Codec.tips.select (b:=fun x ↦ b x = true) hb ht hv⟩
  intro x
  simp only [he x]
  by_cases h : b x = true
  · simp only [h,↓reduceIte]
    exact boxEq ..
  · simp only [h]
    rfl

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
