import FastCellFetch

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line Line.Fixed Level RegularCount
variable {C : ChartZ} {u v : Level.Header}

theorem Axes.Bounds.transpose (h : Axes.Bounds N x C) : Axes.Bounds N x (transposeZ C) := by
  obtain ⟨hs,hx,hb⟩ := h
  refine ⟨hs,hx,(transposeSize C).trans_le hb.size,hb.second,hb.first,?_⟩
  simp only [transposeZ]
  rw [mul_comm C.s.b C.j,mul_comm C.k C.s.a]
  rcases hb.det with he|he <;> omega

namespace BoxRead
open PlaneRead

def run := Axes.run.seq (Rounded.run.seq PlaneRead.run)
def base := max Axes.base (max Rounded.base PlaneRead.base)
def depth :=
  let d := max (Batch.depth Axes.terms) (110-96+Batch.depth Rounded.terms)
  max d (114-96+Batch.depth PlaneRead.terms)

def complete (N x : ℕ) (C : ChartZ) (u v : Level.Header) (M T : Mem w) : Prop :=
  Batch.results T 96 (Axes.values N x C) ∧
  Batch.results T 110 (Rounded.values (Rounded.key N x C)) ∧
  Batch.results T 114 (PlaneRead.output N x C u v) ∧
  (∀ A : Box.Store, PlaneRead.gather T A C u v =
    (Level.gather N A x (denominator N) (.box C u v)).data) ∧
  Stable M T 96 depth

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (p : Parameters N x C u v M) (hb : Axes.Bounds N x C)
    (hu : OrderRead.valid N u) (hv : OrderRead.valid N v) (hc : base ≤ c) :
    run.Works a c m N s M (complete N x C u v M) := by
  obtain ⟨h1,h2,h3⟩ := (show Axes.base ≤ c ∧ Rounded.base ≤ c ∧ PlaneRead.base ≤ c by
    simpa only [base,max_le_iff] using hc)
  refine (Axes.machine g h p.common p.chart hb h1).seq ?_
  intro t T ht hx
  obtain ⟨ha,hf⟩ := hx
  have p' := p.keep hf (by decide)
  refine (Rounded.machine g ht ha p'.factor hb h2).seq ?_
  intro y Y hy hx
  obtain ⟨hk,he⟩ := hx
  have hz := he.results ha (by decide) (by simp [Axes.values])
  have p'' := p'.keep he (by decide)
  refine (PlaneRead.machine g hy p'' hz hk hb hu hv h3).weaken ?_
  intro U hx
  obtain ⟨hd,hj⟩ := hx
  have hi := hj.results hz (by decide) (by simp [Axes.values])
  have hr := hj.results hk (by decide) (by simp [Rounded.values])
  exact ⟨hi,hr,hd,fun A ↦ (PlaneRead.gatherEq g.positiveWidth hi hd A).1,
    (hf.join he (by decide)).join hj (by decide)⟩

open OrderRead (pageHeader)

theorem service (hc : base ≤ c) :
    ∃ B, ∀ a ≥ B, divideWidth c ≤ a ∧
    ∀ N, 2^32 ≤ N → ∀ m x C (s : Bank (a*precision N)) (M : Mem (a*precision N)),
      Ready m N s M → Axes.Bounds N x C →
      Parameters N x C (pageHeader N C) (pageHeader N (transposeZ C)) M →
      run.Finished a c m N s M
        (complete N x C (pageHeader N C) (pageHeader N (transposeZ C)) M) := by
  have hp : 0 < c := lt_of_lt_of_le (by unfold base Axes.base; positivity) hc
  obtain ⟨B,hb⟩ := run.finish hp
  refine ⟨B,?_⟩
  intro a ha
  obtain ⟨hd,hb'⟩ := hb a ha
  refine ⟨hd,?_⟩
  intro N hn m x C s M h hz hq
  exact hb' N hn m s M _ h (machine ⟨hn,hp,hd,rfl⟩ h hq hz
    (OrderRead.header hz) (OrderRead.header hz.transpose) hc)

end BoxRead
end Cells
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
