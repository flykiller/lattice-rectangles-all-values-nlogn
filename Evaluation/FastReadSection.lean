import FastReadPile
import FastReadNear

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
open Calc Level Transfer
variable {N s d D e : α → ℕ} {u : α → Box.Store} {T : α → BankZ} {A : α → Level.Index}

def Section (W : World α) (k q : ℕ) (v : α → Option SmallPart) : Prop :=
  ∃ (active : α → Bool) (far : α → VecZ) (near : α → NearPacket),
    (∀ x, v x = if active x then some ⟨far x,near x⟩ else none) ∧ Flag W.env active ∧
    V W.env far ∧ Near W k q near

theorem Section.part {v : α → Option SmallPart} {q : ℕ} (h : Section W k q v) :
    PartData W.env k q v := by
  obtain ⟨active,far,near,he,ha,hf,b,c,z,t,hb,hb',hc,hz,_⟩ := h
  refine ⟨active,b,far,c,z,t,?_,ha,hb',hf,hc,hz⟩
  intro x
  rw [he x,hb x]

def stage (N s k q d D e : ℕ) (u : Box.Store) (A : Level.Index) (T : BankZ) :=
  let v := (Level.access N u A T s d D e).data
  (emitPart q k (Level.reduce N s v).data).data

theorem stageEq (N s k q d D e : ℕ) (u : Box.Store) (A : Level.Index) (T : BankZ) :
    stage N s k q d D e u A T = if decide (¬e/D*D = e) then
      some ⟨(Level.combine N s (selectedPile N s d e T)).data,
        nearAt N s k q u (atCell N s d e A)⟩ else none := by
  by_cases h : e/D*D = e
  · simp only [stage,Level.access,h,↓reduceIte,decide_not,decide_true,Bool.not_true,
      Bool.false_eq_true]
    rfl
  · simp only [stage,Level.access,h,↓reduceIte,decide_not,decide_false,Bool.not_false]
    rfl

def ShortBank (T : BankZ) :=
  ∀ i j, ((T.getD i #[]).getD j []).length ≤ 3

theorem stageView (g : Codec.Sizes W N s) (z : Codec.boxes.view W u)
    (a : Codec.indexes.view W A) (t : Codec.bank.view W T)
    (h : ∀ x, ShortBank (T x)) (hd : Num W.env d) (hp : Num W.env D)
    (he : Num W.env e) (k q : ℕ) :
    Section W k q (fun x ↦ stage (N x) (s x) k q (d x) (D x) (e x) (u x) (A x) (T x)) := by
  have v := farView g.grid (readPile g.grid t hd he) (fun x ↦ h x _ _)
  have w := nearView g z (planView g.grid a hd he) k q
  exact ⟨_,_,_,fun x ↦ stageEq ..,flag (neg (same ((he.div hp).mul hp) he)),v,w⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
