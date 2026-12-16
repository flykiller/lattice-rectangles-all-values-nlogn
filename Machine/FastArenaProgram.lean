import FastArenaImage

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc World SeriesWork Cells.Setup.Frame
namespace Arena
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}


theorem Recipe.continuation (h : Recipe e) :
    ∃ (u : Fragment) (L C : ℕ),
      ∀ {N m a c w : ℕ}, L ≤ N → C ≤ c → Size N w a c → endAt e N ≤ m →
        Fills N m w (u.cost a c) (u.code a c) (InMemory e N) := by
  obtain ⟨u,L,C,t⟩ := h.build
  refine ⟨u,L,C,?_⟩
  intro N m a c w hL hC g hm s M hr hb
  obtain ⟨r,T,b,hd,ht,_,hv⟩ :=
    t (beginAt hm M) (sound g.large hm M) hL hC g hr (agrees hm hb)
  have he : (readyFrame e).Matches (beginAt hm M) T := ⟨hv.input,hv.data⟩
  have hh : b ≤ u.cost a c * ((N+1)*precision N) := ht
  rw [← Nat.mul_assoc] at hh
  exact ⟨r,T,b,hd,hh,contents hm g.large he⟩

theorem enoughSpace (ha : K+1 ≤ a) (N : ℕ) :
    K*(N+1) ≤ 2^(a*precision N) := by
  have hp := precisionPos N
  have hn : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
  calc
    _ ≤ 2^K*2^precision N :=
      Nat.mul_le_mul (Nat.lt_two_pow_self.le) (by omega)
    _ = 2^(K+precision N) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      have := Nat.mul_le_mul_right (precision N) ha
      rw [Nat.add_mul] at this
      have := Nat.le_mul_of_pos_right K hp
      omega)

def Delivered (p : Program) (e : Codec ℕ) (C K N a : ℕ) :=
  let m := endAt e N
  let w := a*precision N
  Fits p N w m ∧ m+9 ≤ K*(N+1) ∧
  ∃ (st : State w) (j b : ℕ), Runs p m (init w N) st j b ∧
    j ≤ C*(N+1)*precision N ∧ b ≤ 6*a*C*(N+1)*precision N^2 ∧
    InMemory e N st.mem

theorem Recipe.program (h : Recipe e) :
    ∃ K L B, ∀ a ≥ B, ∃ p C, 0 < C ∧ ∀ N, 2^32 ≤ N → L ≤ N → Delivered p e C K N a := by
  obtain ⟨u,L,C,t⟩ := h.continuation
  obtain ⟨K,hk⟩ := endBound h.bound
  let c := C+1
  obtain ⟨B,hb⟩ := Initial.codeRoom u c
  refine ⟨K,L,max B (K+1),?_⟩
  intro a ha
  obtain ⟨hd,hb⟩ := hb a ((le_max_left _ _).trans ha)
  have hc : 0 < c := Nat.succ_pos _
  have he := (widthFacts hc hd).1
  refine ⟨(boot ⋆ₘ u.code a c).program,114+u.cost a c,by omega,?_⟩
  intro N hn hl
  have hz : Size N (a*precision N) a c := ⟨hn,hc,hd,rfl⟩
  have hw := (hk N hn).trans (enoughSpace ((le_max_right _ _).trans ha) N)
  have hr := launch hn he rfl (floor e N) (by omega) (t hl (Nat.le_succ C) hz le_rfl) (hb N hn)
  exact ⟨hr.1,hk N hn,hr.2⟩

end Arena
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
