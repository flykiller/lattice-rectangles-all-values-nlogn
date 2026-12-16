import IntegerPowers
namespace Rectangles.Analysis.Line.ZTransform
open Fixed Safe Far Geometry Final
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Data where
  rotation : VecZ
  radial : VecZ
  samples : Array VecZ
  main : Array VecZ

def expand (N B d e : ℕ) (u : Data) : Inputs :=
  let g := d+e+4
  let t := progression (2^d) B g (2^(B+g),0) u.rotation
  let v := progression (N+1) B g (2^(B+g-d),0) u.radial
  ⟨t.2,u.samples,u.main,v.2⟩

def compute (N B d e : ℕ) (u : Data) :=
  if 2 ≤ N then run N B d (expand N B d e u)
  else (⟨⟨Array.replicate N 0,N⟩,0,0,0⟩ : Output)

noncomputable section
variable {N M i : ℕ} {u : Data}

def extra (M : ℕ) := Safe.levels M + Safe.places M + 4
def high (M : ℕ) := workBits M + extra M
def radix (M : ℕ) := (root (grid M))⁻¹
def growth (M : ℕ) := (boosted M : ℂ)⁻¹

def prepared (N M : ℕ) (u : Data) :=
  expand N (workBits M) (Safe.levels M) (Safe.places M) u

def ready (N M : ℕ) (u : Data) :=
  ‖unpack (high M) u.rotation - radix M‖ ≤ stepSize (high M) ∧
  ‖unpack (high M) u.radial - growth M‖ ≤ stepSize (high M) ∧
  (∀ i < grid M, ‖unpack (workBits M) (load u.samples i) - prunedData M i‖ ≤ 2*stepSize (workBits M)) ∧
  (∀ i, 0 < i → i ≤ N → ‖unpack (workBits M) (load u.main i) - wideSpreadMain M i‖ ≤ 1/16)

theorem powersSize (N M : ℕ) (u : Data) :
    (prepared N M u).twiddle.size = grid M ∧ (prepared N M u).scale.size = N+1 :=
  ⟨(progressionSpec _ _ _ _ _).2.1,(progressionSpec _ _ _ _ _).2.1⟩

theorem growthCap (hM : 2 ≤ M) (hi : i ≤ M) :
    1 ≤ ‖growth M‖ ∧ ‖growth M‖^i ≤ 2^Safe.places M := by
  have hm : 0 < grid M := by have := gridBounds M hM; omega
  obtain ⟨hl,hu⟩ : 0 < boosted M ∧ boosted M < 1 := radiusUnit _ _ hm
  rw [growth,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,inv_pow]
  refine ⟨(one_le_inv₀ hl).mpr hu.le,?_⟩
  have hb := placesError M
  rw [stepSize,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hb
  exact (inv_anti₀ (pow_pos hl M) (pow_le_pow_of_le_one hl.le hu.le hi)).trans
    (hb.trans (by linarith [show (0:ℝ) ≤ 2^Safe.places M by positivity]))

theorem phaseSeed (M : ℕ) : unpack (high M) (2^high M,0) = 1 := by
  apply Complex.ext <;> simp [unpack]

theorem scaleSeed (M : ℕ) :
    unpack (high M) (2^(high M-Safe.levels M),0) = ((grid M:ℂ))⁻¹ := by
  have e : (grid M:ℝ) = 2^Safe.levels M := by simp [grid,Safe.levels]
  have h : Safe.levels M ≤ high M := by unfold high extra; omega
  apply Complex.ext
  · simp only [unpack,Int.cast_pow,Int.cast_ofNat,← Complex.ofReal_natCast,← Complex.ofReal_inv,
      Complex.ofReal_re,e]
    field_simp; rw [← pow_add,Nat.sub_add_cancel h]
  · simp [unpack,← Complex.ofReal_natCast,← Complex.ofReal_inv]

theorem generate (hM : 2 ≤ M) (hm : N ≤ M) (h : ready N M u) :
    admissible N M (prepared N M u) := by
  have hg := (gridBounds M hM).1
  have h0 : 0 < grid M := by omega
  have hr : ‖radix M‖ = 1 := by
    rw [radix,norm_inv,(Poles.primitiveRoot h0).norm'_eq_one h0.ne',inv_one]
  refine ⟨fun i hi => ?_,h.2.2.1,h.2.2.2,fun i _ hi => ?_⟩
  · have hb := exportBound (B:=workBits M) (g:=extra M) (d:=Safe.levels M) (e:=Safe.places M)
      (phaseSeed M) (by simp) hr.ge h.1 rfl (i:=i) hi.le
      (by rw [hr,one_pow]; exact one_le_pow₀ (by norm_num))
    rw [one_mul] at hb
    simp only [prepared,expand]
    rw [(progressionSpec (2^Safe.levels M) _ _ _ _).2.2 i hi]
    exact hb
  · have a : ‖(grid M:ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv,Complex.norm_natCast]; exact inv_le_one_of_one_le₀ (by exact_mod_cast h0)
    have c := growthCap hM (hi.trans hm)
    have hb := exportBound (B:=workBits M) (g:=extra M) (d:=Safe.levels M) (e:=Safe.places M)
      (scaleSeed M) a c.1 h.2.1 rfl (i:=i) (hi.trans (hm.trans hg.le)) c.2
    simp only [prepared,expand]
    rw [(progressionSpec _ _ _ _ _).2.2 i (show i < N+1 by omega)]
    rw [growth,inv_pow,← mul_inv] at hb
    exact hb

def input (N : ℕ) : Data :=
  let M := capacity N
  let B := workBits M
  ⟨encode (high M) (radix M),encode (high M) (growth M),
   digits (grid M) B (Final.samples N),positiveDigits N B (wideSpreadMain M)⟩

theorem inputOK (hn : 2 ≤ N) : ready N (capacity N) (input N) := by
  have h := sourcesOK hn
  exact ⟨encodeBound _ _,encodeBound _ _,h.2.1,h.2.2.1⟩

def solve (N : ℕ) (u : Data) :=
  let M := capacity N
  compute N (workBits M) (Safe.levels M) (Safe.places M) u

theorem solveEq (N : ℕ) (u : Data) :
    solve N u = execute N (prepared N (capacity N) u) := by
  simp only [solve,compute,execute,program,prepared]

theorem directCorrect (N : ℕ) :
    let a := (solve N (input N)).counts.data
    a.size = N ∧ ∀ i < N, a.getD i 0 = ((rectangles (i+1)).card : ℤ) := by
  by_cases hn : 2 ≤ N
  · have hm := (capacityBounds N).1
    have hu := generate (hn.trans hm) hm (inputOK hn)
    obtain ⟨a,_,b,_⟩ := verify hn hu
    rw [solveEq,a]
    exact ⟨b.1,b.2.1⟩
  · simpa only [solve,compute,Final.allCounts,ite_eq_right hn] using allCorrect N

end
end Rectangles.Analysis.Line.ZTransform
