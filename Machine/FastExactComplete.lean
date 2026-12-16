import FastExactAgreement

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open RegularCount CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World CyclicRow.Ram.Flow.Cells.Setup.SeriesWork

open Spread Spread.TwoPass
open scoped Classical
attribute [local irreducible] row columns
structure Checked (a K N : ℕ) : Prop where
  prepared : Fast.Ready N (input N)
  budget : Budget (precision N) (a*precision N)
  allocation : Arena.endAt working N + 9 ≤ K*(N+1)
  addresses : K*(N+1) ≤ 2^(a*precision N)
  memory : Enclosed (2^(a*precision N)) (working.pack N)
  coordinate : 64*N^2 < 2^(a*precision N)
  indices : grid N ≤ 2^(a*precision N) ∧ MainFFT.len N ≤ 2^(a*precision N) ∧
    ∀ i, MainFFT.address N i < 2^(a*precision N)
  point : ∀ s < grid N, ∀ j ∈ keys N s, Fixed.fits (13*precision N) (term N s j)
  summed : ∀ s < grid N, ∀ S ⊆ keys N s, Fixed.fits (13*precision N) (∑ j ∈ S, term N s j)
  values : ∀ i < grid N, Bounded (54*precision N+606) (load (samples N) i)
  sources : SourceWidths N
  parts : ∀ w j keep, Fixed.fits (113*precision N+1642) (keptBucket N w j keep)
  buckets : ∀ w, ∀ j < MainFFT.len N, Fixed.fits (113*precision N+1642)
    (load (TwoPass.raw N (bitsIn N) (Transfer.packet N (row N w))).data j)
  passes : ∀ w, treeFits (tableBits N) (MainFFT.bits N) (MainFFT.len N)
    (MainFFT.makePhase N) (pole N w) (MainFFT.stages N) 0 1
  running : ∀ i, 0 < i → i ≤ N → ∀ k < 2*N.sqrt,
    Bounded (20*precision N+203) (load (scan N k).data i)
  merged : ∀ i, 0 < i → i ≤ N → Bounded (30*precision N+380) (load (data N).main i)
  inverse : ZTransform.width N ≤ 54*precision N+606 ∧ safeTables N (data N)
  accuracy : ∀ i, 0 < i → i ≤ N → ‖combinedValue N (tables N) i - Analysis.target i‖ ≤ 5/16
  integers : FastSieve.exactInput N (coefficients N N (tables N))

theorem verified : ∃ a K, 2048 ≤ a ∧ ∀ N, 2^32 ≤ N → Checked a K N := by
  obtain ⟨a,K,ha,h⟩ := workingSpace
  refine ⟨a,K,ha,fun N hn => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h N hn
  exact ⟨inputOK hn,budget hn ha,h1,h2,h3,positionFits hn ha,indexFits hn ha,
    fun _ hs _ hj => singleWidth hn hs hj,fun _ hs _ ht => partialWidth hn hs ht,
    fun _ hi => samplesWidth hn hi,sourceWidths hn,partialFits hn,
    fun w _ hj => rawFits hn w hj,fun w => (fftWidth hn w).1,
    fun _ hi hu _ hk => scanWidth hi hu hk,fun _ hi hu => combined hn hi hu,
    inverseWidth hn,fun _ hi hu => beforeRounding hn hi hu,afterRounding hn⟩

end Rectangles.Analysis.Digits.Fast.Exact
