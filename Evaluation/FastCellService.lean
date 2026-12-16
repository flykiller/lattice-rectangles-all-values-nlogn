import FastCellBatch

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Batch
open Line
variable {ι : Type} {v : ι → ℤ} {addr : ι → ℕ} {D : ℕ}

def Executed (u : Code) (cost m N k d : ℕ) (s : Bank w) (M : Mem w)
    (xs : List ℤ) : Prop :=
  Fits u.program N w m ∧
  ∃ (st : State w) (t b : ℕ),
    Runs u.program m (⟨0,s,M⟩ : State w) st t b ∧ t ≤ cost ∧ b ≤ 6*w*t ∧
    Ready m N st.reg st.mem ∧ results st.mem k xs ∧
    ∀ i ≥ 9, i < k ∨ k+d ≤ i → st.mem i = M i

theorem machine (fs : List (Formula ι)) (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr v k M) (hv : valid v fs)
    (hb : ∀ i, Width.Small (D*precision N) (v i))
    (hk : 9 ≤ k) (hm : k+depth fs ≤ N) (hc : scale D fs + 3 ≤ c)
    (hlen : (code addr a c k fs).len < 2^w) :
    Executed (code addr a c k fs) (charge addr a c k fs+1) m N k (depth fs) s M
      (fs.map (Formula.eval v)) := by
  have hn := h.space
  have hl := h.tables.room.fits
  have hw := g.digits.1
  obtain ⟨t,T,b,hu,hb',ht,he,hf⟩ := run fs g h hi hv hb hk hm hc
  obtain ⟨j,hj,hj'⟩ := hu.finish (by omega) (by omega)
  exact ⟨Code.fits hn.le (hn.trans_le hl) hl hlen,_,_,_,hj,Nat.succ_le_succ hb',hj',ht,he,hf⟩

theorem uniform (fs : List (Formula ι)) (addr : ι → ℕ) (hk : 9 ≤ k)
    (hm : k+depth fs ≤ 2^32) (hc : scale D fs + 3 ≤ c) :
    ∃ B, ∀ a ≥ B, divideWidth c ≤ a ∧
      ∀ N, 2^32 ≤ N → ∀ m (s : Bank (a*precision N)) (M : Mem (a*precision N)),
      Ready m N s M → ∀ v, Inputs addr v k M → valid v fs →
      (∀ i, Width.Small (D*precision N) (v i)) →
      Executed (code addr a c k fs) (charge addr a c k fs+1) m N k (depth fs) s M
        (fs.map (Formula.eval v)) := by
  obtain ⟨B,hb⟩ := (cubic fs addr c k).room
  refine ⟨max B (divideWidth c)+1,?_⟩
  intro a ha
  have hf : divideWidth c ≤ a := by omega
  refine ⟨hf,?_⟩
  intro N hn m s M h v hi hv hd
  exact machine fs ⟨hn,by omega,hf,rfl⟩ h hi hv hd hk (hm.trans hn) hc
    ((lenLe fs addr (by omega : 1 ≤ a) c k).trans_lt (hb a (by omega) N hn))

end Cells.Batch

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
