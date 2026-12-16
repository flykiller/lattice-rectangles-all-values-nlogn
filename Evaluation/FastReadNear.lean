import FastReadSums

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

namespace Route
open Calc Level
variable {N s : α → ℕ} {a : α → Level.Plan} {u : α → Box.Store}

def Near (W : World α) (k q : ℕ) (v : α → NearPacket) :=
  ∃ (b : α → Bool) (c : α → ChartZ) (z : α → Array AxisData) (t : α → Tips),
    (∀ x, v x = if b x then .box (c x) (z x) (t x) else .flat (t x)) ∧
    Flag W.env b ∧ Chart W.env c ∧ Planes W.env k q z ∧ Codec.tips.view W t

def nearAt (N s k q : ℕ) (u : Box.Store) (a : Level.Plan) :=
  (packNear q k (Level.gather N u s (denominator N) a).data).data

theorem boxEq (N s k q : ℕ) (u : Box.Store) (c : ChartZ) (a b : Level.Header) :
    let v := locate N s u c a b
    let h := (pick N s c a b).address
    let cc := oriented N s c
    nearAt N s k q u (.box c a b) =
      .box cc (collectAxes q k h v).data (corners cc h v).data := rfl

theorem nearView (g : Codec.Sizes W N s) (t : Codec.boxes.view W u)
    (z : Codec.plan.view W a) (k q : ℕ) :
    Near W k q (fun x ↦ nearAt (N x) (s x) k q (u x) (a x)) := by
  obtain ⟨b,v,c,h,j,he,hb,hv,hc,hh,hj⟩ := Codec.planCases z
  let cc := fun x ↦ oriented (N x) (s x) (c x)
  let m := fun x ↦ locate (N x) (s x) (u x) (c x) (h x) (j x)
  let r := fun x ↦ (pick (N x) (s x) (c x) (h x) (j x)).address
  let y := fun x ↦ (corners (cc x) (r x) (m x)).data
  obtain ⟨hc',hf,ht⟩ := collect g hc t hh hj k q
  refine ⟨b,cc,fun x ↦ (collectAxes q k (r x) (m x)).data,fun x ↦ if b x then y x else v x,
    ?_,hb,hc',hf,Codec.tips.select (b:=fun x ↦ b x = true) hb ht hv⟩
  intro x
  simp only [he x]
  by_cases h : b x = true
  · simp only [h,↓reduceIte]
    exact boxEq ..
  · simp only [h]
    rfl

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
