import FastCellSound
import FastCellLength

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line
variable {ι : Type} {v : ι → ℤ} {addr : ι → ℕ} {D : ℕ}

namespace Formula

theorem sufficient (f : Formula ι) (addr : ι → ℕ) (D k : ℕ) :
    let c := f.scale D + 3
    ∃ B, ∀ a ≥ B, divideWidth c ≤ a ∧
      ∀ N, 2^32 ≤ N → (f.emit addr a c k).len < 2^(a*precision N) := by
  intro c
  obtain ⟨B,hb⟩ := (f.cubic addr c k).room
  refine ⟨max B (divideWidth c) + 1,?_⟩
  intro a ha
  exact ⟨by omega,fun N hn ↦ (f.lenLe addr (by omega : 1 ≤ a) c k).trans_lt
    (hb a (by omega) N hn)⟩

theorem machine (f : Formula ι) (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr v k M) (hv : f.valid v)
    (hb : ∀ i, Width.Small (D*precision N) (v i))
    (hk : 9 ≤ k) (hm : k+f.depth ≤ N) (hc : f.scale D + 3 ≤ c)
    (hlen : (f.emit addr a c k).len < 2^w) :
    let u := f.emit addr a c k
    Fits u.program N w m ∧
      ∃ (st : State w) (b t : ℕ),
      Runs u.program m (⟨0,s,M⟩ : State w) st t b ∧ t ≤ f.charge addr a c k + 1 ∧
      b ≤ 6*w*t ∧ Ready m N st.reg st.mem ∧
      decode (st.mem k) = f.eval v ∧
      ∀ i ≥ 9, i < k ∨ k+f.depth ≤ i → st.mem i = M i := by
  intro u
  have hn := h.space
  have hl := h.tables.room.fits
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have he : f.scale D * precision N < c * precision N :=
    Nat.mul_lt_mul_of_pos_right (by omega) hp
  have hw := g.room he
  refine ⟨Code.fits hn.le (hn.trans_le hl) hl hlen,?_⟩
  obtain ⟨t,T,j,hj,hb',ht,hx,hf⟩ := f.run g h hi hv hb hk hm hc
  obtain ⟨b,hu,hu'⟩ := hj.finish (by omega) (by omega)
  exact ⟨_,_,_,hu,Nat.succ_le_succ hb',hu',ht,
    (congrArg decode hx).trans (decoded (f.small hb hp hv) (by omega)),hf⟩

end Formula
end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
