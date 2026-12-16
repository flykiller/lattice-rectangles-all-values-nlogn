import SeedCost
import MainOrder

namespace Rectangles.Analysis.Line.Front
open Fixed ZTransform Seeds Geometry
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N M : ℕ}

structure Tables where
  poles : MainFFT.Columns
  samples : Array VecZ

def assemble (N M : ℕ) (s : Tables) : Data :=
  let uv := seeds M (high M)
  let a := MainFFT.evaluate N M s.poles
  ⟨uv.1,uv.2,s.samples,a.data⟩

def program (N : ℕ) (s : Tables) : Output :=
  if 2 ≤ N then
    let m := Final.capacity N
    compute N (Safe.workBits m) (Safe.levels m) (Safe.places m) (assemble N m s)
  else ⟨⟨Array.replicate N 0,N⟩,0,0,0⟩

noncomputable section
variable {s : Tables}

def valid (M : ℕ) (s : Tables) :=
  s.samples.size = grid M ∧
  s.poles.low.size = MainFFT.len M ∧ s.poles.highOrder.size = MainFFT.len M ∧
  s.poles.groups.size = 2*M.sqrt ∧
  (∀ j < grid M, ‖unpack (Safe.workBits M) (load s.samples j) - Safe.prunedData M j‖ ≤
    2*stepSize (Safe.workBits M)) ∧ MainFFT.accurate M s.poles

def tables (N : ℕ) : Tables :=
  let m := Final.capacity N
  let f := digits (MainFFT.len m) (MainFFT.bits m)
  ⟨⟨f (Safe.wideUniformArray m false),f (Safe.wideUniformArray m true),
     digits (2*m.sqrt) (MainFFT.bits m) (MainFFT.weight3 m)⟩,
   digits (grid m) (Safe.workBits m) (Final.samples N)⟩

theorem tablesOK (hn : 2 ≤ N) : valid (Final.capacity N) (tables N) := by
  let m := Final.capacity N
  have hc : ∀ w, MainFFT.close m w
      (digits (MainFFT.len m) (MainFFT.bits m) (Safe.wideUniformArray m w)) := by
    intro w j hj
    rw [digits,loadFn _ hj]
    refine (encodeBound _ _).trans ?_
    rw [two_mul]; exact le_add_of_nonneg_right (by unfold stepSize; positivity)
  refine ⟨Array.size_ofFn,Array.size_ofFn,Array.size_ofFn,Array.size_ofFn,
    (sourcesOK hn).2.1,hc false,hc true,?_⟩
  intro g hg
  simp only [tables,digits]
  rw [loadFn _ (Finset.mem_Ico.mp hg).2]
  exact encodeBound _ _

theorem downstream (hn : 2 ≤ N) (h : valid (Final.capacity N) s) :
    ZTransform.contract N (assemble N (Final.capacity N) s) := by
  have hm := (Final.capacityBounds N).1
  have hM := hn.trans hm
  obtain ⟨hr,hd⟩ := seedsCorrect hM (high (Final.capacity N))
  exact pipeline hn ⟨hr,hd,h.2.2.2.2.1,fun _ hi hu =>
    MainFFT.readBound hM hm h.2.2.2.2.2 hi hu⟩ h.1 (MainFFT.evaluateCounts hm _).1

def correct (N : ℕ) (s : Tables) :=
  let a := (program N s).counts.data
  a.size = N ∧ ∀ i < N, a.getD i 0 = ((rectangles (i+1)).card : ℤ)

theorem agreed (hn : 2 ≤ N) (h : valid (Final.capacity N) s) : correct N s := by
  have hc := downstream hn h
  have eq : program N s = ZTransform.solve N (assemble N (Final.capacity N) s) := by
    rw [program,ite_eq_left hn]; rfl
  simp only [correct,eq]
  exact ⟨hc.1,hc.2.1⟩

theorem allCorrect (N : ℕ) : correct N (tables N) := by
  by_cases hn : 2 ≤ N
  · exact agreed hn (tablesOK hn)
  · simpa only [correct,program,Final.allCounts,ite_eq_right hn] using Final.allCorrect N

end
end Rectangles.Analysis.Line.Front
