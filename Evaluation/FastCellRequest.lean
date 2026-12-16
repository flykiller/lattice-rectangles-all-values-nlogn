import FastCellStable
import FastCellAddress

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.RequestRead
open Line Line.Fixed Level
variable {r : Row}

def run := Pole.run.seq (Near.run.seq (Peak.run.seq Address.run))

def base := max (max Pole.base Near.base) (max Peak.base Address.base)

def depth :=
  let d := max (Batch.depth Pole.terms) (76-73+Batch.depth Near.terms)
  let e := max d (81-73+max 3 (Batch.depth Peak.terms))
  max e (84-73+Batch.depth Address.terms)

structure Parameters (N x : ℕ) (M : Mem w) : Prop where
  sample : M 9 = (x:Word w)
  grid : M 48 = (denominator N:Word w)
  radius : M 49 = (Short.radius N:Word w)
  bits : M 50 = (precision N:Word w)

theorem Parameters.keep {T : Mem w} {k d : ℕ} (p : Parameters N x M)
    (h : Stable M T k d) (hk : 50 < k) : Parameters N x T :=
  ⟨(h.before (by decide) (by omega)).trans p.sample,
    (h.before (by decide) (by omega)).trans p.grid,
    (h.before (by decide) (by omega)).trans p.radius,
    (h.before (by decide) hk).trans p.bits⟩

def complete (N x : ℕ) (r : Row) (M T : Mem w) : Prop :=
  Address.result T = Series.request N x (denominator N) r ∧ Stable M T 73 depth

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (hp : Parameters N x M) (hr : Batch.results M 68 (RowRead.values r))
    (hb : Pole.Bounds N x r) (hc : base ≤ c) :
    run.Works a c m N s M (complete N x r M) := by
  obtain ⟨⟨hc1,hc2⟩,hc3,hc4⟩ := (show
    (Pole.base ≤ c ∧ Near.base ≤ c) ∧ Peak.base ≤ c ∧ Address.base ≤ c by
      simpa only [base,max_le_iff] using hc)
  have hw := g.positiveWidth
  have hi := Pole.load hw hp.sample hp.grid hp.bits hr
  refine (Pole.machine g h hi hb hc1).seq ?_
  intro t T ht hx
  obtain ⟨hf,hs⟩ := hx
  have hz : decode (T 70) = (r.last : ℤ) := by
    rw [hs.before (i:=70) (by decide) (by decide)]
    exact hr.2.2.1
  refine (Near.machine g ht (Near.load hw hz hf) hb.ratio hb.good.2.2.1 hc2).seq ?_
  intro u U hu hx
  obtain ⟨hj,hs'⟩ := hx
  obtain ⟨hj1,hj2,hj3⟩ := Near.read hw hj
  have hf' := Near.moved hb
  refine (Peak.execute g hu hj2 hf' hc3).seq ?_
  intro v V hv hx
  obtain ⟨hl,hd,hs''⟩ := hx
  have hv' := hs''.results hj2 (by decide) (by simp [fields])
  have hh := (hs.join hs' (by decide)).join hs'' (by decide)
  have h49 := (hp.keep hh (by decide)).radius
  refine (Address.machine g hv (Address.load hw h49 hv' hd) hf' hc4).weaken ?_
  intro W hx
  obtain ⟨he,hs3⟩ := hx
  refine ⟨?_,hh.join hs3 (by decide)⟩
  have hw' := hs3.results hv' (by decide) (by simp [fields])
  apply Address.requestEq hw _ hw' _ _ he
  · rw [hs3.before (i:=76) (by decide) (by decide),hs''.before (i:=76) (by decide) (by decide),hj1]
  · rw [hs3.before (i:=80) (by decide) (by decide),hs''.before (i:=80) (by decide) (by decide),hj3]
  · rw [hs3.before (i:=82) (by decide) (by decide),hl]

theorem uniform (hc : base ≤ c) :
    ∃ B, ∀ a ≥ B, divideWidth c ≤ a ∧
    ∀ N, 2^32 ≤ N → ∀ m x r (s : Bank (a*precision N)) (M : Mem (a*precision N)),
      Ready m N s M → Parameters N x M → Batch.results M 68 (RowRead.values r) →
      Pole.Bounds N x r → run.Finished a c m N s M (complete N x r M) := by
  have hp : 0 < c := lt_of_lt_of_le (by unfold base Pole.base; positivity) hc
  obtain ⟨B,hb⟩ := run.finish hp
  refine ⟨B,?_⟩
  intro a ha
  obtain ⟨hd,hb'⟩ := hb a ha
  refine ⟨hd,?_⟩
  intro N hn m x r s M h hi hr hq
  exact hb' N hn m s M _ h (machine ⟨hn,hp,hd,rfl⟩ h hi hr hq hc)

end Cells.RequestRead
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
