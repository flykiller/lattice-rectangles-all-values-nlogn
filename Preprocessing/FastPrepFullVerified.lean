import FastPrepFullCertificate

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

variable {p q : Program} {C R : ℕ}

theorem runFirst (d : Stages p C N a m) (g : Directory.Exact q R N (a*precision N) m) :
    Fits p N (a*precision N) m ∧ Fits q N (a*precision N) m ∧
    ∃ (st : State (a*precision N)) (j b : ℕ), Runs p m (init (a*precision N) N) st j b ∧
      j ≤ C*(N+1)*precision N ∧ b ≤ 6*a*C*(N+1)*precision N^2 ∧
      Directory.Valid m N st.mem ∧
      ∀ s l r : ℕ, s < grid N → 1 ≤ l → l ≤ N.sqrt+1 → r ≤ N.sqrt →
        ∃ (last : State (a*precision N)) (t cost : ℕ),
          Runs q m (T06.request st N s l r) last t cost ∧ t ≤ R ∧ cost ≤ R*precision N ∧
          Calc.written N s l r last.mem ∧ T06.accurate 1 N s l r last ∧
          Directory.Valid m N last.mem ∧ ∀ i ≥ N, last.mem i = st.mem i := by
  obtain ⟨hp,st,j,b,hj,ht,hb,hv⟩ := d
  exact ⟨hp,g.1,st,j,b,hj,ht,hb,hv,g.2 st hv⟩

theorem verified :
    ∃ L B, ∀ a ≥ B, ∃ (p q : Program) (C R : ℕ), 0 < C ∧ 0 < R ∧
      ∀ N, 2^32 ≤ N → L ≤ N → ∀ m, Relocate.limit N ≤ m → m ≤ 2^(a*precision N) →
        Fits p N (a*precision N) m ∧ Fits q N (a*precision N) m ∧
        ∃ (st : State (a*precision N)) (j b : ℕ), Runs p m (init (a*precision N) N) st j b ∧
          j ≤ C*(N+1)*precision N ∧ b ≤ 6*a*C*(N+1)*precision N^2 ∧
          Directory.Valid m N st.mem ∧
          ∀ s l r : ℕ, s < grid N → 1 ≤ l → l ≤ N.sqrt+1 → r ≤ N.sqrt →
            ∃ (last : State (a*precision N)) (t cost : ℕ),
              Runs q m (T06.request st N s l r) last t cost ∧ t ≤ R ∧ cost ≤ R*precision N ∧
              Calc.written N s l r last.mem ∧ T06.accurate 1 N s l r last ∧
              Directory.Valid m N last.mem ∧ ∀ i ≥ N, last.mem i = st.mem i := by
  obtain ⟨L,B,g⟩ := certificate
  refine ⟨L,B,?_⟩
  intro a ha
  obtain ⟨p,q,C,R,hc,hr,h⟩ := g a ha
  refine ⟨p,q,C,R,hc,hr,?_⟩
  intro N hn hl m hm hw
  obtain ⟨hp,hq⟩ := h N hn hl m hm hw
  exact runFirst hp hq

end Full
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
