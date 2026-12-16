import CachedQuery
namespace Rectangles.Analysis.Digits.Cached
open Line Line.Fixed Line.ZTransform Sweep
set_option maxHeartbeats 280000
set_option maxRecDepth 8192

def stepCached (N : ℕ) (u : Array ℤ) (a : Slots) (s : ℕ) (r : State) : State :=
  let fresh := a.getD s []
  let activeNow := Sweep.advance N s fresh r.live
  let count := fresh.length + r.live.length
  let z := (sample N u s (activeNow.map Prod.fst)).eval (Safe.workBits N)
  ⟨activeNow,r.data.push z,r.visits+count,max r.peak count⟩

def compute (N n : ℕ) : State :=
  let a := schedule N (events N)
  let u := weightTable N
  n.fold (fun s _ r => stepCached N u a s r) ⟨[],#[],0,0⟩

def samples (N : ℕ) := (compute N (grid N)).data

noncomputable section
variable {N n : ℕ}

theorem follows (N n : ℕ) :
    (compute N n).live = (Sweep.scan N n).live ∧
    (compute N n).visits = (Sweep.scan N n).visits ∧
    (compute N n).peak = (Sweep.scan N n).peak ∧
    (compute N n).data.size = n := by
  induction n with
  | zero => simp [compute,Sweep.scan,Nat.fold_zero]
  | succ n ih =>
    have he : compute N (n+1) =
        stepCached N (weightTable N) (schedule N (events N)) n (compute N n) := by
      simp only [compute,Nat.fold_succ]
    have hs : Sweep.scan N (n+1) =
        Sweep.step N (schedule N (events N)) n (Sweep.scan N n) := by
      simp only [Sweep.scan,Nat.fold_succ]
    simp only [he,hs,stepCached,Sweep.step,ih.1,ih.2.1,ih.2.2.1,Array.size_push,ih.2.2.2,and_self]

theorem accurate (hn : 2 ≤ N) (hg : n ≤ grid N) :
    ∀ i < n, ‖unpack (Safe.workBits N) (load (compute N n).data i) - Safe.prunedData N i‖ ≤
      stepSize (Safe.workBits N) := by
  induction n with
  | zero => exact fun i hi => by omega
  | succ n ih =>
    intro i hi
    have hs : n < grid N := hg
    have he : compute N (n+1) =
        stepCached N (weightTable N) (schedule N (events N)) n (compute N n) := by
      simp only [compute,Nat.fold_succ]
    rw [he]
    simp only [stepCached,load,Array.getD_eq_getD_getElem?,Array.getElem?_push,(follows N n).2.2.2]
    by_cases h : i = n
    · subst i
      have hv : Valid N n (compute N n).live := by
        rw [(follows N n).1]
        exact (invariant hn hs.le).1
      have hh := (sampleGood hn hs (nextValid hs hv)).accurate (Safe.workBits N)
      simpa only [starts,Array.getD_eq_getD_getElem?,ite_true,Option.getD_some] using! hh
    · rw [ite_eq_right h,← Array.getD_eq_getD_getElem?]
      exact ih hs.le i (by omega)

end
end Rectangles.Analysis.Digits.Cached
