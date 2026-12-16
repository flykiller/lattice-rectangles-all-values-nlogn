import FastReapTail

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Exit
variable {r t : Bank w} {D b d j' : ℕ}

structure Prepared (N : ℕ) (T : Mem w) : Prop where
  input : T 9 = (N:Word w)
  source : T 20 = (pos N:Word w)
  block : output N T

theorem prepareAny {e : Codec ℕ} {a' : ℕ → ℕ} (a : Arena.Recipe e)
    (pointer : Num (Arena.readyFrame e).world.env (fun x ↦ a' x.N)) :
    ∃ (u : Fragment) (L C : ℕ),
      ∀ {N m a c w : ℕ}, L ≤ N → C ≤ c → Size N w a c →
      Arena.endAt e N ≤ m →
      Fills N m w (u.cost a c) (u.code a c)
        (fun T ↦ Arena.InMemory e N T ∧ T 20 = (a' N:Word w)) := by
  obtain ⟨u,L,C,t⟩ := a.build
  obtain ⟨v,L',C',d⟩ := (World.realize pointer.val).build 20 le_rfl
  refine ⟨u.seq v,max L L',max C C',?_⟩
  intro N m a c w hL hC g hm s M hr hb
  let x := Arena.beginAt hm M
  obtain ⟨r,T,b,hd,ht,hr',hv⟩ :=
    t x (Arena.sound g.large hm M) ((le_max_left ..).trans hL)
      ((le_max_left ..).trans hC) g hr (Arena.agrees hm hb)
  have he : (Arena.readyFrame e).Matches x T := ⟨hv.input,hv.data⟩
  have hh : (Arena.readyFrame e).world.loaded x m T :=
    ⟨⟨g.large,(Arena.floor ..).trans hm⟩,rfl,he⟩
  obtain ⟨r',T',b',hd',ht',_,hs,hk⟩ :=
    d x ((le_max_right ..).trans hL) ((le_max_right ..).trans hC) g hr' hh
  have hmem := Arena.contents hm g.large (he.keep le_rfl hk g.large)
  refine ⟨r',T',_,hd.seq hd',?_,hmem,?_⟩
  · have hb' : b ≤ u.cost a c*((N+1)*precision N) := ht
    have hc' := ht'.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos N) (precisionPos N)))
    change _ ≤ (u.cost a c+v.cost a c)*(N+1)*precision N
    rw [Nat.mul_assoc,Nat.add_mul]
    exact Nat.add_le_add hb' hc'
  · change T' 20 = ((a' N:ℤ):Word w) at hs
    rwa [Int.cast_natCast] at hs

theorem prepare :
    ∃ (u : Fragment) (L C : ℕ),
      ∀ {N m a c w : ℕ}, L ≤ N → C ≤ c → Size N w a c →
      Arena.endAt Answers.solved N ≤ m →
      Fills N m w (u.cost a c) (u.code a c) (Prepared N) := by
  obtain ⟨u,L,C,d⟩ := prepareAny (a':=pos) Answers.assembled pointer
  refine ⟨u,L,C,?_⟩
  intro N m a c w hl hc g hm s M hr hb
  obtain ⟨t,T,b,hd,ht,hv,hp⟩ := d hl hc g hm s M hr hb
  exact ⟨t,T,b,hd,ht,hv.1,hp,present hv⟩

end Exit
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
