import IntegerFFT
import SieveEnd

namespace Rectangles.Analysis.Line.ZTransform
open Fixed Safe Far
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

structure Inputs where
  twiddle : Array VecZ
  samples : Array VecZ
  main : Array VecZ
  scale : Array VecZ

def transform (D : ℤ) (d : ℕ) (u : Inputs) :=
  build D (2^d) u.twiddle u.samples d 0 1

-- The two columns share one complex transform. A single final division
-- rounds the combined result directly to integers.
def combine (D : ℤ) (u : Inputs) (t : Buffer) (i : ℕ) :=
  mac D (load u.main i) (load u.scale i) (load t.data i)

def pairsOut (N : ℕ) (D : ℤ) (u : Inputs) (t : Buffer) :=
  let Q := D*D
  Array.ofFn fun i : Fin (N+1) =>
    if i.val = 0 then (0,0) else shrink Q (combine D u t i.val)

def estimates (a : Array VecZ) : Estimates :=
  fun w i => if w then (load a i).2 else (load a i).1

structure Output where
  counts : FastSieve.Meter ℤ
  loads : ℕ
  outputs : ℕ
  peak : ℕ

def run (N B d : ℕ) (u : Inputs) : Output :=
  let D := (2:ℤ)^B
  let t := transform D d u
  let a := pairsOut N D u t
  ⟨FastSieve.recover N (estimates a),t.loads,t.outputs,t.peak⟩

noncomputable section
variable {N M i : ℕ}
def admissible (N M : ℕ) (u : Inputs) :=
  let B := workBits M
  (∀ i < grid M, ‖unpack B (load u.twiddle i) - (root (grid M))⁻¹ ^ i‖ ≤ stepSize B) ∧
  (∀ i < grid M, ‖unpack B (load u.samples i) - prunedData M i‖ ≤ 2*stepSize B) ∧
  (∀ i, 0 < i → i ≤ N → ‖unpack B (load u.main i) - wideSpreadMain M i‖ ≤ 1/16) ∧
  (∀ i, 0 < i → i ≤ N → ‖unpack B (load u.scale i) - scaleOut M i‖ ≤ stepSize B)

def digits (n B : ℕ) (f : ℕ → ℂ) :=
  Array.ofFn fun i : Fin n => encode B (f i.val)
def positiveDigits (n B : ℕ) (f : ℕ → ℂ) :=
  Array.ofFn fun i : Fin (n+1) => if i.val = 0 then (0,0) else encode B (f i.val)

def sources (N : ℕ) : Inputs :=
  let M := Final.capacity N
  let B := workBits M
  ⟨digits (grid M) B (fun i => (root (grid M))⁻¹ ^ i),
   digits (grid M) B (Final.samples N),
   positiveDigits N B (wideSpreadMain M),positiveDigits N B (scaleOut M)⟩

theorem sampleBound (hN : 2 ≤ N) (hi : i < grid (Final.capacity N)) :
    ‖Final.samples N i - prunedData (Final.capacity N) i‖ ≤ stepSize (workBits (Final.capacity N)) := by
  obtain ⟨hl,_,_⟩ := Final.capacityBounds N
  unfold Final.samples
  split
  · rename_i h
    let m := Final.capacity N
    have hm : 2^32 ≤ m := h.trans hl
    have hz : integerAll m = putAll m := funext (integerAllEq m)
    have hbuild : integerBuild m = Fixed.build m := by simp only [integerBuild,Fixed.build,hz]
    have hb := Fixed.nodeInputBound (N:=m) (s:=i) (Fixed.preciseComplete hm) hm hi
    rw [Fixed.buildEq hm,← hbuild] at hb
    exact hb
  · exact routedInputBound hN i

theorem sourcesOK (hN : 2 ≤ N) : admissible N (Final.capacity N) (sources N) := by
  let m := Final.capacity N
  let B := workBits m
  have he : stepSize B ≤ 1/16 := by
    refine le_trans ?_ (placesStep m)
    unfold stepSize
    exact inv_anti₀ (by positivity) (Words.grow (by unfold B workBits; omega))
  simp only [admissible,sources,digits,positiveDigits]
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi hu => ?_,fun i hi hu => ?_⟩
  · rw [loadFn _ hi]
    exact encodeBound _ _
  · rw [loadFn _ hi]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Final.samples N i) _).trans
      ((add_le_add (encodeBound _ _) (sampleBound hN hi)).trans_eq (two_mul _).symm)
  · rw [loadFn _ (show i < N+1 by omega)]
    simp only [ite_eq_right hi.ne']
    exact (encodeBound _ _).trans he
  · rw [loadFn _ (show i < N+1 by omega)]
    simp only [ite_eq_right hi.ne']
    exact encodeBound _ _

def outValue (M : ℕ) (u : Inputs) (i : ℕ) :=
  unpack (workBits M) (load (transform (2^workBits M) (Safe.levels M) u).data i)

def ideal (M : ℕ) := Radix.dft (Safe.levels M) (root (grid M))⁻¹ (prunedData M)

theorem ampOne (hM : 2 ≤ M) : 1 ≤ amplitude M := by
  have h : (1:ℝ) ≤ grid M := by exact_mod_cast (show 1 ≤ grid M by have := gridBounds M hM; omega)
  unfold amplitude
  linarith [one_le_pow₀ (n := 3) h]

theorem transformError {u : Inputs} (hM : 2 ≤ M) (h : admissible N M u) (hi : i < grid M) :
    ‖outValue M u i - ideal M i‖ ≤ grid M * stepSize (places M) := by
  have hm : 0 < grid M := by omega
  have hz := Poles.primitiveRoot hm
  have hn : ‖(root (grid M))⁻¹‖ = 1 := by rw [norm_inv,hz.norm'_eq_one hm.ne',inv_one]
  have hp : (root (grid M))⁻¹ ^ grid M = 1 := by rw [inv_pow,hz.pow_eq_one,inv_one]
  refine le_trans (precisionError (workBits M) (grid M) u.twiddle u.samples (Safe.levels M) 0 1
    (u := prunedData M) (ampOne hM) hn hp ?_ (fun j _ => pointBound hM j) ?_ i hi) (rawBound M)
  · intro j
    rw [one_mul,phase,← SharedFFT.period hp j]
    exact h.1 _ (Nat.mod_lt j hm)
  · intro j hj
    rw [one_mul,zero_add]
    exact h.2.1 j hj

end
end Rectangles.Analysis.Line.ZTransform
