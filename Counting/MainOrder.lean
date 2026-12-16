import MainDivisors
namespace Rectangles.Analysis.Line.MainFFT
open Fixed ZTransform
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N M i : ℕ}

structure Columns where
  low : Array VecZ
  highOrder : Array VecZ
  groups : Array VecZ

def mix (i : ℕ) (u v w : VecZ) : VecZ :=
  u + times (i,0) v + times (0,(i:ℤ)^2) w

def readOrder (M i : ℕ) (a b c : Array VecZ) :=
  let j := address M i
  mix i (load a j) (load b j) (load c i)

structure Built where
  data : Array VecZ
  loads : ℕ
  outputs : ℕ
  peak : ℕ
  visits : ℕ

def evaluate (N M : ℕ) (s : Columns) :=
  let t := makePhase M
  let a := pass M t s.low
  let b := pass M t s.highOrder
  let c := divideScan N (groups M) s.groups
  let D := (2:ℤ)^(bits M-Safe.workBits M)
  let r := Array.ofFn fun i : Fin (N+1) =>
    if i.val = 0 then (0,0) else ZTransform.shrink D (readOrder M i.val a.data b.data c.data)
  (⟨r,a.loads+b.loads,a.outputs+b.outputs,max a.peak (a.data.size+b.peak),c.ticks⟩ : Built)

noncomputable section

def accurate (M : ℕ) (s : Columns) :=
  close M false s.low ∧ close M true s.highOrder ∧ close3 M s.groups

theorem mixEq (B i : ℕ) (a b c : VecZ) :
    unpack B (mix i a b c) = unpack B a + (i:ℂ)*unpack B b + (i:ℂ)^2*unpack B c*Complex.I := by
  rw [mix,unpackAdd,unpackAdd]
  apply Complex.ext <;> simp [unpack,times,Complex.mul_re,Complex.mul_im,pow_two] <;> ring

theorem combinedError (hM : 2 ≤ M) (hn : N ≤ M) {s : Columns} (h : accurate M s)
    (hi : 0 < i) (hu : i ≤ N) :
    let a := pass M (makePhase M) s.low
    let b := pass M (makePhase M) s.highOrder
    let c := divideScan N (groups M) s.groups
    ‖unpack (bits M) (readOrder M i a.data b.data c.data) - Safe.wideSpreadMain M i‖ ≤ 1/128 := by
  have ha := passError hM false h.1 i
  have hb := passError hM true h.2.1 i
  have hc := divisorError hM hn h.2.2 hi hu
  simp only [readOrder,mixEq,Safe.wideSpreadMain,ite_eq_right hi.ne']
  rw [add_sub_add_comm,add_sub_add_comm,← mul_sub,← sub_mul]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,Complex.norm_natCast,norm_mul,Complex.norm_I,mul_one]
  have hp : (i:ℝ) ≤ 2^precision M := by exact_mod_cast (hu.trans hn).trans (precisionBound M)
  have he : stepSize (precision M+9) + (i:ℝ)*stepSize (precision M+9) ≤ 1/256 := by
    rw [← one_add_mul,stepSize,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),pow_add]
    linarith only [hp,one_le_pow₀ (n:=precision M) (by norm_num : (1:ℝ) ≤ 2)]
  exact (add_le_add ((add_le_add ha (mul_le_mul_of_nonneg_left hb (by positivity))).trans he) hc).trans_eq
    (by norm_num)

theorem readBound (hM : 2 ≤ M) (hn : N ≤ M) {s : Columns} (h : accurate M s)
    (hi : 0 < i) (hu : i ≤ N) :
    ‖unpack (Safe.workBits M) (load (evaluate N M s).data i) - Safe.wideSpreadMain M i‖ ≤ 1/16 := by
  have hB : Safe.workBits M ≤ bits M := by
    have := Safe.bitsLinear hM
    unfold bits magnitude
    omega
  have hS : stepSize (Safe.workBits M) ≤ 1/16 := by
    exact (inv_anti₀ (by positivity : 0 < (2:ℝ)^Safe.places M)
      (Words.grow (by unfold Safe.workBits; omega))).trans (Safe.placesStep M)
  simp only [evaluate]
  rw [loadFn _ (show i < N+1 by omega)]
  simp only [ite_eq_right hi.ne']
  rw [shrinkEq (Safe.workBits M) (bits M-Safe.workBits M),Nat.add_sub_of_le hB]
  have h0 := combinedError hM hn h hi hu
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (quantTight (Safe.workBits M) _) h0).trans (by linarith only [hS]))

theorem evaluateCounts (hn : N ≤ M) (s : Columns) :
    let a := evaluate N M s
    a.data.size = N+1 ∧ a.loads = 2*len M ∧ a.outputs = 2*(stages M*len M) ∧
    a.peak ≤ 3*len M ∧ a.visits ≤ (precision M+5)*M+1 := by
  have ha := charges (2^bits M) (len M) (makePhase M) s.low (stages M) 0 1
  have hb := charges (2^bits M) (len M) (makePhase M) s.highOrder (stages M) 0 1
  simp only [evaluate,pass,Array.size_ofFn,ha.1,ha.2.1,ha.2.2.1,hb.2.1,hb.2.2.1,true_and]
  refine ⟨?_,?_,?_,divideWork hn s.groups⟩
  · unfold len; omega
  · unfold len; omega
  · have := ha.2.2.2
    have := hb.2.2.2
    unfold len at *
    omega

end
end Rectangles.Analysis.Line.MainFFT
