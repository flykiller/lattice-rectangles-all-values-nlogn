import FastCanopyRecord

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
namespace Mesh
variable {E : Codec γ} {z : γ} {I J R : α → ℕ}
variable {f : α → ℕ → ℕ → ℕ → γ}

def layout (E : Codec γ) (z : γ) := ((E.array z).array #[]).array #[]

def matrix (n m d : ℕ) (f : ℕ → ℕ → ℕ → γ) :=
  Array.ofFn fun i : Fin n ↦
    Array.ofFn fun j : Fin m ↦
      Array.ofFn fun r : Fin d ↦ f i.val j.val r.val

def line (n t : ℕ) := (t+3)*n+1
def cost (n m d t : ℕ) := line n (line m (line d t))

theorem measure (m : Measured E) (z : γ) : Measured (layout E z) :=
  Measured.array (Measured.array (Measured.array m _) _) _

theorem read (a : Packed W (layout E z) (fun x ↦ matrix (n x) (p x) k (f x)))
    (hi : Num W.env I) (hj : Num W.env J) (hr : Num W.env R)
    (hu : ∀ x, I x < n x) (hv : ∀ x, J x < p x) (hw : ∀ x, R x < k) :
    Packed W E (fun x ↦ f x (I x) (J x) (R x)) := by
  let row := fun x i j ↦ Array.ofFn fun r : Fin k ↦ f x i j r.val
  have ha := tabGet (E:=(E.array z).array #[]) (deflt:=#[])
    (f:=fun x (i : Fin (n x)) ↦ Array.ofFn fun j : Fin (p x) ↦ row x i.val j.val)
    a (fun x ↦ ⟨I x,hu x⟩) hi
  have hb := tabGet (E:=E.array z) (deflt:=#[]) (f:=fun x (j : Fin (p x)) ↦ row x (I x) j.val)
    ha (fun x ↦ ⟨J x,hv x⟩) hj
  exact tabGet (E:=E) (deflt:=z) (f:=fun x (r : Fin k) ↦ f x (I x) (J x) r.val)
    hb (fun x ↦ ⟨R x,hw x⟩) hr

theorem issue (h : Measured E) (hn : Num W.env n) (hp : Num W.env p)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i j r : β → ℕ}, Extends U W q →
      Num U.env i → Num U.env j → Num U.env r → (∀ y, i y < n (q y)) →
      (∀ y, j y < p (q y)) → (∀ y, r y < k) →
      Issued U (fun y ↦ E.pack (f (q y) (i y) (j y) (r y))) (fun y ↦ t (q y))) :
    Issued W (fun x ↦ (layout E z).pack (matrix (n x) (p x) k (f x))) (fun x ↦ cost (n x) (p x) k (t x)) := by
  let row := fun x i j ↦ Array.ofFn fun r : Fin k ↦ f x i j r.val
  refine Issued.tabulate (E:=(E.array z).array #[])
    (f:=fun x (i : Fin (n x)) ↦ Array.ofFn fun j : Fin (p x) ↦ row x i.val j.val)
    (t:=fun x ↦ line (p x) (line k (t x))) (Measured.array (Measured.array h _) _) hn ?_
  intro β U q i v hi hl
  refine Issued.tabulate (E:=E.array z)
    (f:=fun y (j : Fin (p (q y))) ↦ row (q y) (i y) j.val)
    (t:=fun y ↦ line k (t (q y))) (Measured.array h _) (v.number hp) ?_
  intro δ D u j w hj hm
  refine Issued.tabulate (E:=E)
    (f:=fun a (r : Fin k) ↦ f (q (u a)) (i (u a)) (j a) r.val)
    (t:=fun a ↦ t (q (u a))) h (Num.const k) ?_
  intro κ G l r e hr hg
  exact step (e.trans (w.trans v)) (e.number (w.number hi)) (e.number hj) hr
    (fun a ↦ hl (u (l a))) (fun a ↦ hm (l a)) hg

end Mesh
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
