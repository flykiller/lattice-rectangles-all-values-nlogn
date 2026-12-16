import FastPrepUnits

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


/-- The factor precision N is shared by the whole computation. -/
def Work (u : Fragment) (a c m N : ℕ) (s : Bank w) (M : Mem w) (P : Mem w → Prop) : Prop :=
  ∃ t T b, Run m (u.code a c) s M t T b ∧ b ≤ u.cost a c*precision N ∧
    Ready m N t T ∧ P T

theorem once (h : u₁.Works a c m N s M P) : Work u₁ a c m N s M P := by
  obtain ⟨r,T,b,hd,ht,hr,hp⟩ := h
  exact ⟨r,T,b,hd,ht.trans (Nat.le_mul_of_pos_right _ (precisionPos N)),hr,hp⟩

theorem Work.weaken (h : Work u₁ a c m N s M P) (hp : ∀ T, P T → Q T) :
    Work u₁ a c m N s M Q := by
  obtain ⟨r,T,b,hd,ht,hr,he⟩ := h
  exact ⟨r,T,b,hd,ht,hr,hp T he⟩

theorem Work.seq (h : Work u₁ a c m N s M P)
    (j : ∀ t T, Ready m N t T → P T → Work u₂ a c m N t T Q) :
    Work (u₁.seq u₂) a c m N s M Q := by
  obtain ⟨r,T,b,hd,ht,hr,hp⟩ := h
  obtain ⟨z,U,i,hu,hi,hz,hq⟩ := j r T hr hp
  refine ⟨z,U,_,hd.seq hu,?_,hz,hq⟩
  rw [Fragment.seq,Nat.add_mul]
  exact Nat.add_le_add ht hi

structure Computes (W : World α) (f : α → ℤ) : Prop where
  narrow : W.Narrow f
  build : ∀ k ≥ 20, ∃ (u : Fragment) (L C : ℕ),
    ∀ x, L ≤ W.N x → ∀ {a c w m : ℕ} {s : Bank w} {M : Mem w},
      C ≤ c → Size (W.N x) w a c → Ready m (W.N x) s M → W.loaded x m M →
      Work u a c m (W.N x) s M (fun T ↦ T k = (f x:Word w) ∧ Keeps (W.N x) k M T)

def env (W : World α) (x : α) (i : {f : α → ℤ // Computes W f}) := i.val x

theorem Computes.z (h : Computes W f) : Z (env W) f := Z.input (E := env W) ⟨f,h⟩

theorem fast (h : W.Reads f) : Computes W f := by
  refine ⟨h.narrow,?_⟩
  intro k hk
  obtain ⟨u,L,C,t⟩ := h.build k hk
  exact ⟨u,L,C,fun x hl _ _ _ _ _ _ hc g hr hx ↦ once (t x hl hc g hr hx)⟩

theorem scalar (h : Z W.env f) : Z (env W) f := (fast (World.realize h)).z

theorem number (h : Num W.env n) : Num (env W) n := scalar h.val

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
