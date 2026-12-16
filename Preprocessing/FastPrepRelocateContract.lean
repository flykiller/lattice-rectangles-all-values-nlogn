import FastPrepRelocateImage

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


namespace Relocate
open Cells.Setup.Frame Directory Assembly

theorem Room.run (h : Room X) (r : X.HasRoot) :
    ∃ (u : Fragment) (L C : ℕ),
      ∀ x, X.Sound x → L ≤ X.N x → ∀ {w a c : ℕ} {s : Bank w} {M : Mem w},
        C ≤ c → Size (X.N x) w a c → Ready (X.space x) (X.N x) s M → X.Matches x M →
        ∃ t T b, Run (X.space x) (u.code a c) s M t T b ∧
          b ≤ u.cost a c * (X.N x*precision (X.N x)) ∧ Directory.Valid (X.space x) (X.N x) T := by
  obtain ⟨u,L,C,g⟩ := (h.build r).1
  refine ⟨u,L,C,?_⟩
  intro x hx hl w a c s M hc sz rd hm
  obtain ⟨t,T,b,hb,ht,hr,hv⟩ := g x hx hl hc sz rd hm
  exact ⟨t,T,b,hb,ht,h.valid hx hr ⟨hv.input,hv.data⟩⟩

end Relocate
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
