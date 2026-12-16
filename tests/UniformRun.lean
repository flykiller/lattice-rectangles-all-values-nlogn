import TableMachine

/- The workspace bound can be computed from the constants and N alone.
   Extra unused memory gives exactly the same run. In particular the
   existential memory size in Paper.Main does not transmit advice. -/
namespace Rectangles.Paper.Uniform
open Analysis
variable {p : Program} {w m n j k b c : ℕ} {s t u : State w}

theorem extendStep (hm : m ≤ n) (h : step p m s = some (t,c)) :
    step p n s = some (t,c) := by
  cases hpc : p[s.pc]? with
  | none => simp [step, hpc] at h
  | some i =>
    cases i with
    | read d a =>
      by_cases ok : (s.reg a).val < m
      · simpa [step, hpc, ok, ok.trans_le hm] using h
      · simp [step, hpc, ok] at h
    | write a x =>
      by_cases ok : (s.reg a).val < m
      · simpa [step, hpc, ok, ok.trans_le hm] using h
      · simp [step, hpc, ok] at h
    | halt => simp [step, hpc] at h
    | _ => simpa [step, hpc] using h

theorem extend (hm : m ≤ n) (h : Runs p m s t j b) : Runs p n s t j b := by
  induction h with
  | halt hh => exact .halt hh
  | more hx _ ih => exact .more (extendStep hm hx) ih

theorem unique (h : Runs p m s t j b) (g : Runs p m s u k c) :
    t = u ∧ j = k ∧ b = c := by
  induction h generalizing u k c with
  | halt hh =>
    cases g with
    | halt _ => exact ⟨rfl,rfl,rfl⟩
    | more hg _ => simp [step, hh] at hg
  | more hx _ ih =>
    cases g with
    | halt hg => simp [step, hg] at hx
    | more hy rest =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hy))
      obtain ⟨rfl,rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl,rfl⟩

theorem independent (h : Runs p m s t j b) (g : Runs p n s u k c) :
    t = u ∧ j = k ∧ b = c :=
  unique (extend (le_max_left m n) h) (extend (le_max_right m n) g)

/-- Largest addressable allocation allowed by the bit-space bound. -/
def capacity (a C N : ℕ) := min (2^(a*precision N)) (C*(N+1)/a - 9)

theorem enlarge {a C N : ℕ} (ha : 0 < a) (hf : Fits p N (a*precision N) m)
    (hb : (m+9)*(a*precision N) ≤ C*(N+1)*precision N) :
    let M := capacity a C N
    m ≤ M ∧ Fits p N (a*precision N) M ∧ M+9 ≤ C*(N+1) ∧
      (M+9)*(a*precision N) ≤ C*(N+1)*precision N := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  rw [← Nat.mul_assoc] at hb
  have small := (Nat.le_div_iff_mul_le ha).mpr (Nat.le_of_mul_le_mul_right hb hp)
  have lower : m ≤ capacity a C N := le_min hf.2.2.1 (by omega)
  have upper : capacity a C N ≤ 2^(a*precision N) := min_le_left _ _
  have fit : Fits p N (a*precision N) (capacity a C N) :=
    ⟨hf.1.trans lower,hf.2.1,upper,hf.2.2.2⟩
  have limit : capacity a C N ≤ C*(N+1)/a-9 := min_le_right _ _
  have full : capacity a C N+9 ≤ C*(N+1)/a := by omega
  refine ⟨lower,fit,full.trans (Nat.div_le_self _ _),?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le ha).mp full)

/-- One input, one fixed program, explicit memory size, exact output and
    four costs. Every terminating run from this input agrees on the final
    state, instruction count and charge, even at a different allocation. -/
theorem oneRun :
    ∃ (code : Program) (a C : ℕ), 0 < a ∧ 0 < C ∧ ∀ N,
      let W := a*precision N
      let M := capacity a C N
      Fits code N W M ∧ (TableProgram.run N).size = N ∧
      ∃ (last : State W) (ticks bitsUsed : ℕ),
        Runs code M (init W N) last ticks bitsUsed ∧
        Exact N last ∧ (∀ i < N, ((last.mem i).val : ℤ) = (TableProgram.run N).getD i 0) ∧
        ticks ≤ C*(N+1)*precision N ∧ M+9 ≤ C*(N+1) ∧
        bitsUsed ≤ C*(N+1)*precision N^2 ∧ (M+9)*W ≤ C*(N+1)*precision N ∧
        (∀ l ≥ M, Runs code l (init W N) last ticks bitsUsed) ∧
        ∀ (l : ℕ) (v : State W) (r d : ℕ),
          Runs code l (init W N) v r d → v = last ∧ r = ticks ∧ d = bitsUsed := by
  obtain ⟨q,ha,_,all⟩ := TableProgram.certified
  have hc : 0 < q.total := by
    obtain ⟨_,_,_,_,_,_,_,_,_,h,_,_⟩ := all 0
    rw [zero_add,Nat.mul_one] at h
    omega
  refine ⟨q.program,q.scale,q.total,ha,hc,fun N => ?_⟩
  obtain ⟨hf,hs,z,r,d,hr,he,ho,hj,_,hb,ht⟩ := all N
  obtain ⟨hm,hf',hs',ht'⟩ := enlarge ha hf ht
  have run := extend hm hr
  exact ⟨hf',hs,z,r,d,run,he,ho,hj,hs',hb,ht',fun _ h => extend h run,
    fun _ _ _ _ h => independent h run⟩

#print axioms oneRun
open Lean in
run_cmd do
  for a in ← Lean.collectAxioms ``oneRun do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo "Uniform run verified"
end Rectangles.Paper.Uniform
