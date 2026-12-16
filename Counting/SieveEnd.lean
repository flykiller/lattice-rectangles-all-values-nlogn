import SieveMoments
import FastRecovery

namespace Rectangles.FastSieve
open Analysis Geometry Sieve
variable {N : ℕ} {f : Estimates}

def workBound (N : ℕ) := (16+6*levels N)*N+5

theorem revBound (N : ℕ) : (plan N N).rev.length ≤ N+1 := by
  rw [(planSpec N N le_rfl).2.1,List.length_reverse]
  exact (List.length_filter_le _ _).trans_eq List.length_range

theorem recoverWork (N : ℕ) (f : Estimates) : (recover N f).ticks ≤ workBound N := by
  rw [charge,workBound]
  have h := revBound N
  have g := visitsBound N
  nlinarith only [h,g]

-- Peak number of logical cells of the sieve flags, list, the two copied
-- columns, and result. Input cells and a constant number of registers are extra.
def cells (N : ℕ) (f : Estimates) :=
  let t := plan N N
  t.flags.data.size+t.rev.length+(column N false t.rev (f false)).data.size+
    (column N true t.rev (f true)).data.size+(recover N f).data.size

def certified (N : ℕ) (f : Estimates) :=
  (recover N f).data.size = N ∧
  (∀ i < N, read (recover N f) i = ((rectangles (i+1)).card : ℤ)) ∧
  (recover N f).ticks ≤ workBound N ∧ cells N f ≤ 5*N+4 ∧
  (∀ w, safeColumn N w (f w)) ∧
  weightsOK N (xTable N f) (yTable N f) ∧
  ∀ k ≤ N, let s := (stream N k (xTable N f) (yTable N f)).acc
           smallState N k s ∧ (k < N → smallOutput N s (k+1:ℕ))

theorem recovery (hf : exactInput N f) : certified N f := by
  obtain ⟨hs,he⟩ := recoverSpec hf
  have hw := weightsBound hf
  refine ⟨hs,fun i hi => (he i hi).trans (formulaCounts hi),recoverWork N f,?_,
    everySweep hf,hw,fun k hk => ?_⟩
  · simp only [cells,(planSpec N N le_rfl).1,(columnPrimitive hf false).1,
      (columnPrimitive hf true).1,hs]
    have := revBound N
    omega
  · have hm := momentBound hw hk
    exact ⟨hm,fun h => outputBound hm hk (by omega) h⟩

end Rectangles.FastSieve
