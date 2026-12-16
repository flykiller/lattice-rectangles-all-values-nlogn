import FastSignalFinish

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Sweep Line.ZTransform
def nextSample (N : ℕ) (g : ℕ) (u : Tables) (a : Slots) (s : ℕ) (r : State) : State :=
  let fresh := a.getD s []
  let activeNow := Sweep.advance N s fresh r.live
  let count := fresh.length + r.live.length
  let z := sample N g u s (activeNow.map Prod.fst)
  ⟨activeNow,r.data.push z,r.visits+count,max r.peak count⟩

def compute (N g : ℕ) (T : Tables) (n : ℕ) : State :=
  let a := schedule N (events N)
  n.fold (fun s _ r => nextSample N g T a s r) ⟨[],#[],0,0⟩

def samples (N g : ℕ) (T : Tables) := (compute N g T (grid N)).data

variable {g n : ℕ}

theorem follows (N g : ℕ) (T : Tables) (n : ℕ) :
    (compute N g T n).live = (Sweep.scan N n).live ∧
    (compute N g T n).visits = (Sweep.scan N n).visits ∧
    (compute N g T n).peak = (Sweep.scan N n).peak ∧
    (compute N g T n).data.size = n := by
  induction n with
  | zero => simp [compute,Sweep.scan,Nat.fold_zero]
  | succ n ih =>
    have he : compute N g T (n+1) =
        nextSample N g T (schedule N (events N)) n (compute N g T n) := by
      simp only [compute,Nat.fold_succ]
    have hs : Sweep.scan N (n+1) =
        Sweep.step N (schedule N (events N)) n (Sweep.scan N n) := by
      simp only [Sweep.scan,Nat.fold_succ]
    simp only [he,hs,nextSample,Sweep.step,ih.1,ih.2.1,ih.2.2.1,Array.size_push,ih.2.2.2,and_self]

theorem accurate (hn : 2^32 ≤ N) (ha : accuracy ≤ g) (hg : n ≤ grid N) :
    ∀ i < n, ‖unpack (Safe.workBits N) (load (compute N g (tables N g) n).data i) - Safe.prunedData N i‖ ≤
      2*stepSize (Safe.workBits N) := by
  induction n with
  | zero => exact fun i hi => by omega
  | succ n ih =>
    intro i hi
    have hs : n < grid N := hg
    have he : compute N g (tables N g) (n+1) =
        nextSample N g (tables N g) (schedule N (events N)) n (compute N g (tables N g) n) := by
      simp only [compute,Nat.fold_succ]
    rw [he]
    simp only [nextSample,load,Array.getD_eq_getD_getElem?,Array.getElem?_push,(follows N g _ n).2.2.2]
    by_cases h : i = n
    · subst i
      have hv : Valid N n (compute N g (tables N g) n).live := by
        rw [(follows N g _ n).1]
        exact (invariant (by omega) hs.le).1
      have hh := sampleGood hn hs ha (nextValid hs hv)
      simpa only [starts,Array.getD_eq_getD_getElem?,ite_true,Option.getD_some] using! hh
    · rw [ite_eq_right h,← Array.getD_eq_getD_getElem?]
      exact ih hs.le i (by omega)

end Rectangles.Analysis.Digits.Fast.Signal
