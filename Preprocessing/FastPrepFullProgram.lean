import FastPrepFullStart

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


namespace Full
open Cells.Setup.Frame Directory
attribute [local irreducible] Relocate.limit Directory.words

/-- The suffix runs in exactly the memory supplied by the initial arithmetic program. -/
theorem continuation :
    ∃ (u : Fragment) (L C : ℕ),
      ∀ {N m a c w : ℕ}, L ≤ N → C ≤ c → Size N w a c → Relocate.limit N ≤ m →
        Fills N m w (u.cost a c) (u.code a c) (Directory.Valid m N) := by
  obtain ⟨⟨u,L,C,t⟩,data⟩ := complete
  refine ⟨u,L,C,?_⟩
  intro N m a c w hL hC g hm s M hr hb
  have hx := sound g.large hm M
  obtain ⟨r,T,b,hd,ht,hu,hv⟩ :=
    t (takeInput hm M) hx hL hC g hr (matchesInput hm hb)
  have he : delivered.Matches (takeInput hm M) T := ⟨hv.input,hv.data⟩
  have hh : b ≤ u.cost a c * ((N+1)*precision N) := ht
  rw [← Nat.mul_assoc] at hh
  exact ⟨r,T,b,hd,hh,data.valid (x := takeInput hm M) ⟨hx.large,hx.room⟩ hu he⟩

def Stages (p : Program) (C N a m : ℕ) :=
  Fits p N (a*precision N) m ∧
    ∃ (st : State (a*precision N)) (j b : ℕ), Runs p m (init (a*precision N) N) st j b ∧
      j ≤ C*(N+1)*precision N ∧ b ≤ 6*a*C*(N+1)*precision N^2 ∧
      Directory.Valid m N st.mem

theorem program :
    ∃ L B, ∀ a ≥ B, ∃ p C, 0 < C ∧ ∀ N, 2^32 ≤ N → L ≤ N →
      ∀ m, Relocate.limit N ≤ m → m ≤ 2^(a*precision N) → Stages p C N a m := by
  obtain ⟨u,L,C,t⟩ := continuation
  let c := C+1
  obtain ⟨B,h⟩ := Initial.codeRoom u c
  refine ⟨L,B,?_⟩
  intro a ha
  obtain ⟨hd,hb⟩ := h a ha
  have hc : 0 < c := Nat.succ_pos _
  have he := (widthFacts hc hd).1
  refine ⟨(boot ⋆ₘ u.code a c).program,114+u.cost a c,by omega,?_⟩
  intro N hn hl m hm hw
  have hz : Size N (a*precision N) a c := ⟨hn,hc,hd,rfl⟩
  exact launch hn he rfl ((low _).trans hm) hw (t hl (Nat.le_succ C) hz hm) (hb N hn)

end Full
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
