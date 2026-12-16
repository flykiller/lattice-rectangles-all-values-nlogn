import FastLedgerColumnsBits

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Bins
namespace Sum
variable {f : α → ℕ → VecZ} {a : ℕ → VecZ}

def code := output.pair output
def data (n : ℕ) (g : ℕ → VecZ) :=
  (result 1 n (fun _ ↦ 0) (fun i ↦ (g i).1),result 1 n (fun _ ↦ 0) (fun i ↦ (g i).2))
def time (n : ℕ) := 6*n+17
theorem measure : Measured code := Measured.pair measureOutput _
theorem length (n : ℕ) (g : ℕ → VecZ) : (code.pack (data n g)).length = 11 := by
  rw [code,data,Codec.pairLength,words,words]

theorem totals (n : ℕ) (g : ℕ → VecZ) :
    (value (fun _ ↦ 0) (fun i ↦ (g i).1) n 0,
      value (fun _ ↦ 0) (fun i ↦ (g i).2) n 0) = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp only [value,sum_range_succ,ite_true] at *
    rw [← ih]
    rfl

theorem fetch (g : Packed W code (fun x ↦ data (n x) (f x))) :
    V W.env (fun x ↦ ∑ i ∈ range (n x), f x i) := by
  have ha := Bins.read (p:=fun _ ↦ 1) (n:=n) (addr:=fun _ _ ↦ 0) (f:=fun x i ↦ (f x i).1)
    g.split.1 (Num.const 0) (fun _ ↦ by decide)
  have hb := Bins.read (p:=fun _ ↦ 1) (n:=n) (addr:=fun _ _ ↦ 0) (f:=fun x i ↦ (f x i).2)
    g.split.2 (Num.const 0) (fun _ ↦ by decide)
  exact V.eq (u:=fun x ↦ (value (fun _ ↦ 0) (fun i ↦ (f x i).1) (n x) 0,
    value (fun _ ↦ 0) (fun i ↦ (f x i).2) (n x) 0)) ⟨ha,hb⟩ (fun x ↦ totals ..)

theorem issue (hn : Num W.env n)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) → V U.env (fun y ↦ f (q y) (i y))) :
    Issued W (fun x ↦ code.pack (data (n x) (f x))) (fun x ↦ time (n x)) := by
  have a : Inputs W (fun _ ↦ 1) n (fun _ _ ↦ 0) (fun x i ↦ (f x i).1) :=
    ⟨Num.const 1,hn,fun _ _ _ ↦ by decide,fun v hi hl ↦ ⟨Num.const 0,(step v hi hl).re⟩⟩
  have b : Inputs W (fun _ ↦ 1) n (fun _ _ ↦ 0) (fun x i ↦ (f x i).2) :=
    ⟨Num.const 1,hn,fun _ _ _ ↦ by decide,fun v hi hl ↦ ⟨Num.const 0,(step v hi hl).im⟩⟩
  exact (Issued.pair measureOutput a.run b.run).bound
    (by intro x _;rw [cost,Group.Patch.fee,time];omega)

end Sum
end Bins
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
