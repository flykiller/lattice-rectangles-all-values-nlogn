import FastCanopyFine
import FastPanelQueryWire

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Fine
open Panel
variable {g : ℕ} {I J R : α → ℕ}

def cache (N g : ℕ) := Panel.prepare N g (storedBits N g)

structure Ready (W : World α) (g : ℕ) : Prop where
  bank : Tapes.Present W (Cook.bank g)
  sheet : Tapes.Present W (result g)

theorem Ready.extend (a : Ready W g) (v : Extends U W q) : Ready U g :=
  ⟨a.bank.extend v,a.sheet.extend v⟩

theorem Ready.view (a : Ready W g) : Panel.layout.view W (fun x ↦ cache (W.N x) g) :=
  ⟨Packed.view a.bank,Packed.view a.sheet⟩

theorem loaded (h : Cook.Inputs W) (a : Tapes.Present W solved) :
    Tapes.Present W Ledger.complete ∧ Ready W Signal.accuracy := by
  obtain ⟨u,v⟩ := Tapes.Present.split a
  have he : Tapes.Present W Ledger.complete := u.split.1.split.1
  exact ⟨he,(Cook.loaded (Ledger.unpack h he).2.1).2.1,v⟩

theorem read (h : Cook.Inputs W) (a : Ready W g) (hs : Num W.env I) (hj : Num W.env J) :
    V W.env (fun x ↦ (Panel.solve (W.N x) g (I x) (J x)).1) ∧
    V W.env (fun x ↦ (Panel.solve (W.N x) g (I x) (J x)).2) := by
  have hv := fun b ↦ (h.queryWire a.view hs hj (h.storedUnit g) g b).eval _ (h.workUnit g)
  exact ⟨hv false,hv true⟩

theorem correct {s : ℕ} (hn : 2^32 ≤ N) (hj : j ∈ Safe.keys N s) (g : ℕ) :
    ‖unpack (work N g) (Panel.solve N g s j).1 -
      Window.W (Panel.slope N) (Analysis.order N) (safePoint N s^j)‖ ≤ stepSize (g*precision N) ∧
    ‖unpack (work N g) (Panel.solve N g s j).2 -
      Window.dotW (Panel.slope N) (Analysis.order N) (safePoint N s^j)‖ ≤ stepSize (g*precision N) :=
  Panel.simultaneous hn (mem_filter.mp hj).1 (mem_filter.mp hj).2 g

end Fine
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
