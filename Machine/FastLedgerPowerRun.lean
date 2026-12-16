import FastLedgerPowerBudget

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Powers
open Factors Trial
variable {b : α → ℕ} {a' : α → ℕ}

def entries := archive.via Factors.span
def prepared := Trial.found.both entries

theorem space : Tapes.LinearSpace entries := by
  refine ⟨107,?_⟩
  intro N hn
  obtain ⟨_,hu,hs,_⟩ := limits hn
  exact (Powers.volume (Factors.span N)).trans (by nlinarith only [hn,hu,hs])

theorem timeBound (hn : 2^32 ≤ N) :
    amount (Factors.span N) (rowCost (precision N)) ≤ 285*(N*precision N) := by
  obtain ⟨_,hu,hs,_⟩ := limits hn
  refine (Powers.totalTime ..).trans ?_
  have hp := Nat.le_mul_of_pos_right N (precisionPos N)
  nlinarith only [hn,hu,hs,hp,Nat.mul_le_mul_left (precision N) hs]

theorem spanBig (hn : 2^32 ≤ N) : 2 < Factors.span N := by
  have ht : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  unfold Factors.span
  omega

theorem issue (h : Cook.Inputs W) (a : Tapes.Present W Trial.found) : Issued.Total W entries :=
  Issued.total (Powers.generate (Trial.loaded h a) (fun x ↦ spanBig (h.large x))) 285
    (fun _ hx ↦ timeBound hx)

theorem recipe : Arena.Recipe Powers.prepared :=
  Issued.chain Trial.recipe (Measured.via measureArchive _) Powers.space Powers.issue

structure Data (W : World α) (b : α → ℕ) : Prop extends Info W b where
  records : Packed W archive b

theorem loaded (h : Cook.Inputs W) (a : Tapes.Present W Powers.prepared) :
    Data W (fun x ↦ Factors.span (W.N x)) := by
  have ha := Tapes.Present.split (d:=Trial.found) (e:=entries) a
  exact ⟨(Trial.loaded h ha.1).toInfo,ha.2⟩

theorem Data.extend (h : Data W b) (v : Extends U W q) : Data U (fun y ↦ b (q y)) :=
  ⟨h.toInfo.extend v,h.records.extend v⟩

theorem Data.position (h : Data W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hi : Num W.env n) (he : ∀ x, n x < primary (p x)) :
    Num W.env (fun x ↦ index (p x) (n x)) := by
  have hu := tabGet (E:=rowCode) (deflt:=empty) (f:=fun x (i : Fin (b x)) ↦ pair i.val)
    h.records (fun x ↦ ⟨p x,hl x⟩) hp
  exact access hu hi he

end Powers
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
