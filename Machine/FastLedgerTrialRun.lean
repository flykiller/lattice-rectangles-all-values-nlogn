import FastLedgerTrialBudget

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
namespace Trial
open Factors
variable {b : α → ℕ} {a' : α → ℕ}

def seeds := course.via Factors.span
def found := prepared.both seeds

theorem space : Tapes.LinearSpace seeds := by
  refine ⟨205,?_⟩
  intro N hn
  obtain ⟨_,hu,hs,_⟩ := limits hn
  exact (volume (Factors.span N)).trans (by nlinarith only [hn,hu,hs])

theorem timeBound (hn : 2^32 ≤ N) :
    amount (Factors.span N) (fee (precision N)) ≤ 560*(N*precision N) := by
  obtain ⟨_,hu,hs,_⟩ := limits hn
  refine (totalTime ..).trans ?_
  have hp := Nat.le_mul_of_pos_right N (precisionPos N)
  nlinarith only [hn,hu,hs,hp,Nat.mul_le_mul_left (precision N) hs]

theorem issue (h : Cook.Inputs W) (a : Tapes.Present W prepared) : Issued.Total W seeds :=
  Issued.total (generate (Factors.loaded h a)) 560 (fun _ hx ↦ timeBound hx)

theorem recipe : Arena.Recipe found :=
  Issued.chain Factors.recipe (Measured.via measureCourse _) space issue

structure Primes (W : World α) (b : α → ℕ) : Prop extends Info W b where
  roots : Packed W course b

theorem loaded (h : Cook.Inputs W) (a : Tapes.Present W found) :
    Primes W (fun x ↦ Factors.span (W.N x)) := by
  have ha := Tapes.Present.split (d:=prepared) (e:=seeds) a
  exact ⟨Factors.loaded h ha.1,ha.2⟩

theorem Primes.extend (h : Primes W b) (v : Extends U W q) :
    Primes U (fun y ↦ b (q y)) := ⟨h.toInfo.extend v,h.roots.extend v⟩

theorem Primes.seed (h : Primes W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hu : ∀ x, (p x).Prime) :
    Num W.env (fun x ↦ val (OddAxis.search (p x)).1) :=
  (Trial.read h.roots hp hl).eq fun x ↦ elected (hu x)

end Trial
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
