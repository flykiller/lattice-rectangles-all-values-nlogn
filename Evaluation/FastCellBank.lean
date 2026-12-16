import FastCellRanks
import FastLevelAccess
import FastCellCoords

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N : ℕ} 

namespace Cells.Corner
open Line Line.Fixed Level RegularCount Build

def Each {α : Type} (z : α) (p : α → Prop) (xs : Array α) := ∀ i, p (xs.getD i z)

theorem eachEmpty {α : Type} {z : α} {p : α → Prop} (h : p z) : Each z p #[] := by
  intro i
  simpa [Array.getD] using h

theorem eachFn {α : Type} {z : α} {p : α → Prop} {n : ℕ} {f : Fin n → α}
    (h : p z) (hf : ∀ i, p (f i)) : Each z p (Array.ofFn f) := by
  intro i
  by_cases hi : i < n
  · rw [tabGet _ _ hi]
    exact hf _
  · rw [Direction.getFn _ _ hi]
    exact h

def validPlane {α : Type} (z : α) (p : α → Prop) := Each #[] (Each z p)

theorem blank {α : Type} {z : α} {p : α → Prop} (h : p z) :
    validPlane z p #[] := eachEmpty (eachEmpty h)

theorem stored {α : Type} {z : α} {p : α → Prop} {N M : ℕ} {f : VecZ → α}
    (h : p z) (hf : ∀ i, p (f i)) : validPlane z p (writePlane N M f) := by
  unfold writePlane axisStore
  exact eachFn (eachEmpty h) (fun _ ↦ eachFn h (fun _ ↦ hf _))

def validPair (N : ℕ) (u : Box.Block × Box.Block) := Small N u.1 ∧ Small N u.2
def validRows (N : ℕ) := validPlane (Box.empty,Box.empty) (validPair N)
def validPage (N : ℕ) (v : Box.PageZ) :=
  validPlane #[] (validPlane #[] (validRows N)) v.pages

theorem pairEmpty (N : ℕ) : validPair N (Box.empty,Box.empty) := ⟨empty N,empty N⟩
theorem rowsEmpty (N : ℕ) : validRows N #[] := blank (pairEmpty N)
theorem pageEmpty (N : ℕ) : validPage N ⟨#[],#[]⟩ := blank (blank (rowsEmpty N))

theorem rows {f : OrderCode → Box.Block} (a b : ℕ) (hf : ∀ c, Small N (f c)) :
    validRows N (Catalogue.rows a b f) := by
  unfold Catalogue.rows axisStore
  exact eachFn (eachEmpty (pairEmpty N)) (fun _ ↦ eachFn (pairEmpty N) (fun _ ↦
    ⟨hf _,hf _⟩))

theorem bank (hn : 2^32 ≤ N) (dirs : ℕ → ℕ → Array VecZ) :
    validPlane ⟨#[],#[]⟩ (validPage N) (Direction.store N dirs) := by
  unfold Direction.store Catalogue.bank Catalogue.bankFrom
  apply eachFn (eachEmpty (pageEmpty N))
  intro i
  apply eachFn (pageEmpty N)
  intro j
  dsimp only
  split
  · rename_i hsize
    have hz : (gridBox (2^i.val) (2^j.val)).card ≤ 192*Line.rad N^2 := by
      rw [gridCard]
      exact hsize
    apply stored (blank (rowsEmpty N))
    intro k
    apply stored (rowsEmpty N)
    intro l
    exact rows _ _ (fun c ↦ computed hn (i.val,j.val) hz _ _ _ _ (k,l) c)
  · exact pageEmpty N

theorem opened (hn : 2^32 ≤ N) (dirs : ℕ → ℕ → Array VecZ)
    (C : ChartZ) (h : Level.Header) (k : Key) :
    Small N (Level.openBox N (Direction.store N dirs) C h k).data.2 := by
  have hp := bank hn dirs h.shape.1 h.shape.2
  obtain ⟨h0,h1⟩ := hp (PlaneRead.horizontal N k.1.1) (PlaneRead.vertical N k.1.2)
    (PlaneRead.horizontal N k.2.1) (PlaneRead.vertical N k.2.2)
    (h.address.code.1.1-1).toNat (h.address.code.1.2+((C.s.A+1:ℕ):ℤ)).toNat
  simp only [Level.openBox,Level.pageC,Level.two,Series.get,Level.plane,Level.fetchC]
  split
  · exact h1
  · exact h0

theorem address (hn : 2^32 ≤ N) (C : ChartZ) :
    (OrderRead.pageHeader N C).address.first ≤ 2^precision N ∧
    (OrderRead.pageHeader N C).address.stop ≤ 2^precision N := by
  let H := OrderRead.pageHeader N C
  have he := (opened hn Direction.table C H ((0,0),(0,0))).length
  rw [Level.openBoxEq] at he
  simp only [Level.direct,H,OrderRead.pageHeader,Level.header,Box.locate,Box.bounds] at he ⊢
  exact ⟨(rank _ _).trans he,(rank _ _).trans he⟩

end Cells.Corner
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
