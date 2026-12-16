import FastPrepTapeMake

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


namespace Tapes
open Cells.Setup.Frame
variable {d e : Codec ℕ} {a' : Codec γ} {f' : ℕ → γ}

theorem left {u v : List ℤ} (h : Enclosed k (World.join u v)) : Enclosed k u := by
  refine ⟨le_trans ?_ h.length,fun z hz ↦ h.cells z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))⟩
  simp only [World.join,List.length_cons,List.length_append]
  omega

theorem right {u v : List ℤ} (h : Enclosed k (World.join u v)) : Enclosed k v := by
  refine ⟨le_trans ?_ h.length,fun z hz ↦ h.cells z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))⟩
  simp only [World.join,List.length_cons,List.length_append]
  omega

theorem parts (h : BSize.Record (d.both e)) : BSize.Record d ∧ BSize.Record e := by
  obtain ⟨K,b,hb⟩ := h
  exact ⟨⟨K,b,fun N hn ↦ left (v := e.pack N) (hb N hn)⟩,
    ⟨K,b,fun N hn ↦ right (u := d.pack N) (hb N hn)⟩⟩

theorem measuredBoth (h : Measured e) (d : Codec ℕ) : Measured (d.both e) :=
  Measured.via (Measured.pair h d) _

end Tapes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
