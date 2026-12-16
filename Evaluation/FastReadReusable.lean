import FastReadInvoke
import FastCalcBudget

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Directory
open Calc
variable {D L C : ℕ} {u : Fragment}

def Handles (ask : Program) (C N w m : ℕ) :=
  Fits ask N w m ∧
  ∀ (st : State w), Valid m N st.mem → ∀ s l r : ℕ,
    s < grid N → 1 ≤ l → l ≤ N.sqrt+1 → r ≤ N.sqrt →
    ∃ (last : State w) (t b : ℕ),
      Runs ask m (T06.request st N s l r) last t b ∧ t ≤ C ∧ b ≤ C*precision N ∧
      T06.accurate 1 N s l r last ∧ Valid m N last.mem ∧
      ∀ i ≥ N, last.mem i = st.mem i

theorem handles (h : Answers D u L C) (hn : 2^32 ≤ N) (hx : L ≤ N) (hd : Bounded D N)
    (hc : C ≤ c) (g : Size N w a c) (ht : Valid m N M)
    (hl : (u.code a c).len < 2^w) :
    Handles (u.code a c).program (Pack.budget a (u.cost a c+1)) N w m := by
  have hm := ht.room
  have hw := ht.tables.room.fits
  refine ⟨Code.fits hm.le (hm.trans_le hw) hw hl,?_⟩
  intro st hv s l r hs hi hj hk
  let x : Args D := ⟨N,s,l,r,hn,hs,hi,hj,hk,hd⟩
  obtain ⟨_,last,t,b,hr,h₁,h₂,he,hv',hf⟩ := call h x hx st hc g hv hl
  rw [g.width] at h₂
  obtain ⟨ht',hb⟩ := Pack.queryBound N a _ h₁ h₂
  exact ⟨last,t,b,hr,ht',hb,he,hv',hf⟩

/-- The ask program is fixed before N or any query is supplied. This
    theorem does not assume a particular first call or query order. -/
theorem reusable (D : ℕ) :
    ∃ L B, ∀ a ≥ B, ∃ (ask : Program) (C : ℕ), 0 < C ∧
      ∀ N, 2^32 ≤ N → L ≤ N → Bounded D N →
        ∀ m (M : Mem (a*precision N)), Valid m N M → Handles ask C N (a*precision N) m := by
  obtain ⟨u,L,C,h⟩ := answers D
  obtain ⟨B,hb⟩ := (u.cubic (C+1)).room
  refine ⟨L,max B (divideWidth (C+1))+1,?_⟩
  intro a ha
  refine ⟨(u.code a (C+1)).program,Pack.budget a (u.cost a (C+1)+1),
    by unfold Pack.budget; omega,?_⟩
  intro N hn hx hd m M ht
  have hz : Size N (a*precision N) a (C+1) := ⟨hn,by omega,by omega,rfl⟩
  exact handles h hn hx hd (by omega) hz ht
    ((u.length a _ (by omega)).trans_lt (hb a (by omega) N hn))

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
