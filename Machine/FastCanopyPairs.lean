import FastCanopyNumbers
import FastLedgerBinsRun
import FastLedgerBlockRead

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

abbrev Body := ℕ → ℕ → ℕ → VecZ

structure Evaluates (W : World α) (f : Body) : Prop where
  data : Cook.Inputs W
  eval : ∀ {β : Type} {U : World β} {q : β → α} {S J : β → ℕ}, Extends U W q →
    Num U.env S → Num U.env J → (∀ y, S y < grid (U.N y)) →
    (∀ y, J y ∈ Safe.keys (U.N y) (S y)) → V U.env (fun y ↦ f (U.N y) (S y) (J y))

def part (d : Bool) (z : VecZ) : ℤ := if d then z.2 else z.1
def projected (f : Body) (d : Bool) (N i : ℕ) := part d (contribution N (f N) i)

namespace Evaluates
variable {f : Body} (h : Evaluates W f)
include h

theorem extend (v : Extends U W q) : Evaluates U f :=
  ⟨h.data.extend v,fun e ↦ h.eval (e.trans v)⟩

theorem compute {I : α → ℕ} (hi : Num W.env I) (hl : ∀ x, I x < slots (W.N x)) :
    V W.env (fun x ↦ contribution (W.N x) (f (W.N x)) (I x)) := by
  apply Block.chooseVec (Numbers.selected h.data hi).val
  · intro β U q v ha
    have hu := h.data.extend v
    have hs := Numbers.sample hu (v.number hi)
    have hj := Numbers.index hu (v.number hi)
    have hv (y : β) : alive (U.N y) (I (q y)) := by rw [v.size]; exact ha y
    have hl' (y : β) : I (q y) < slots (U.N y) := by rw [v.size]; exact hl _
    refine (h.eval v hs hj (fun y ↦ (hv y).1) (fun y ↦
      (decoded (by have := hu.large y;omega) (hl' y) (hv y)).1)).eq ?_
    intro y
    rw [v.size,contribution,ite_eq_left (ha y)]
  · intro β U q v ha
    exact (V.const 0).eq (fun y ↦ by rw [contribution,ite_eq_right (ha y)])

theorem inputs (d : Bool) : Bins.Inputs W (fun x ↦ grid (W.N x)) (fun x ↦ slots (W.N x))
    (fun x ↦ addr (W.N x)) (fun x ↦ projected f d (W.N x)) := by
  refine ⟨h.data.modulus, Numbers.count h.data,fun _ _ _ ↦ addrLt _ _,?_⟩
  intro β U q i v hi hl
  have he := (h.extend v).compute hi (fun y ↦ by rw [v.size];exact hl y)
  have ht := Numbers.destination (h.data.extend v) hi
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at he ht
  refine ⟨ht,?_⟩
  cases d
  · exact he.re
  · exact he.im

end Evaluates
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
