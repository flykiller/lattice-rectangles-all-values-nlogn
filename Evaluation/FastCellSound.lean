import FastCellFormula

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line
variable {ι : Type} {v : ι → ℤ} {addr : ι → ℕ} {D : ℕ}

def Returns (m N : ℕ) (s : Bank w) (M : Mem w) (u : Code) (cost k depth : ℕ) (x : ℤ) :=
  ∃ t T b, Run m u s M t T b ∧ b ≤ cost ∧ Ready m N t T ∧ T k = (x:Word w) ∧
    ∀ i ≥ 9, i < k ∨ k+depth ≤ i → T i = M i

theorem Writes.single {u : Code} {cost : ℕ} {x : ℤ} (h : Writes m N s M u cost k x) :
    Returns m N s M u cost k 1 x := by
  obtain ⟨t,T,b,hu,hb,hr,he,hf⟩ := h
  exact ⟨t,T,b,hu,hb,hr,he,fun i hi hj ↦ hf i hi (by omega)⟩

namespace Formula

theorem run (f : Formula ι) (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr v k M) (hv : f.valid v)
    (hb : ∀ i, Width.Small (D*precision N) (v i))
    (hk : 9 ≤ k) (hm : k+f.depth ≤ N) (hc : f.scale D + 3 ≤ c) :
    Returns m N s M (f.emit addr a c k) (f.charge addr a c k) k f.depth (f.eval v) := by
  induction f generalizing k s M with
  | input i =>
    obtain ⟨_,hj,he⟩ := hi i
    have hu : k < N := by rw [depth] at hm; omega
    refine (arithmeticAt (.op .band) g h (hj.trans hu) (hj.trans hu) hu ?_).single
    rw [Arithmetic.value,selfAnd,he]
    rfl
  | nat x =>
    have hu : k < N := by rw [depth] at hm; omega
    exact (literalAt a h hu x).single
  | pair o l r il ir =>
    obtain ⟨hl,hr,ho⟩ := hv
    rw [scale] at hc
    rw [depth] at hm
    have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
    have h1 := l.depthPos
    have h2 := r.depthPos
    obtain ⟨t,T,b,hu,hu',ht,he,hf⟩ := il h hi hl hk (by omega) (by omega)
    have hi' : Inputs addr v (k+1) T :=
      hi.keep (by omega) (fun i hi hj ↦ hf i hi (Or.inl hj))
    obtain ⟨u,U,d,hv,hv',hu'',he',hf'⟩ :=
      ir ht hi' hr (by omega) (by omega) (by omega)
    let L := max (l.scale D) (r.scale D)
    have hx : Width.Small (L*precision N) (l.eval v) :=
      (l.small hb hp hl).up (Nat.mul_le_mul_right _ (le_max_left _ _))
    have hy : Width.Small (L*precision N) (r.eval v) :=
      (r.small hb hp hr).up (Nat.mul_le_mul_right _ (le_max_right _ _))
    have hw : L*precision N+2 < c*precision N := by
      have hh := Nat.mul_le_mul_right (precision N) (show L+3 ≤ c by unfold L; omega)
      rw [Nat.add_mul] at hh
      omega
    have hk' : U k = (l.eval v:Word w) := (hf' k hk (Or.inl (by omega))).trans he
    obtain ⟨z,Z,j,hj,hj',hz,hy',hz'⟩ :=
      binarySpec (i:=k) (j:=k+1) o g hu'' (by omega) (by omega) (by omega : k < N) hk' he' hx hy ho hw
    rw [emit,charge,eval,depth]
    refine ⟨z,Z,_,hu.seq (hv.seq hj),Nat.add_le_add hu' (Nat.add_le_add hv' hj'),hz,hy',?_⟩
    intro i hi hj
    rw [hz' i hi (by omega),hf' i hi (by omega),hf i hi (by omega)]

end Formula
end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
