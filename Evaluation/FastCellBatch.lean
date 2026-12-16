import FastCellMachine

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Batch
open Line
variable {ι : Type} {v : ι → ℤ} {addr : ι → ℕ} {D : ℕ}

def code (addr : ι → ℕ) (a c k : ℕ) : List (Formula ι) → Code
  | [] => .cpu (.one 3)
  | f :: fs => f.emit addr a c k ⋆ₘ code addr a c (k+1) fs

def charge (addr : ι → ℕ) (a c k : ℕ) : List (Formula ι) → ℕ
  | [] => 1
  | f :: fs => f.charge addr a c k + charge addr a c (k+1) fs

def scale (D : ℕ) : List (Formula ι) → ℕ
  | [] => 0
  | f :: fs => max (f.scale D) (scale D fs)

def depth : List (Formula ι) → ℕ
  | [] => 0
  | f :: fs => max f.depth (depth fs + 1)

def valid (v : ι → ℤ) : List (Formula ι) → Prop
  | [] => True
  | f :: fs => f.valid v ∧ valid v fs

def results (T : Mem w) (k : ℕ) : List ℤ → Prop
  | [] => True
  | x :: xs => decode (T k) = x ∧ results T (k+1) xs

theorem lenLe (fs : List (Formula ι)) (addr : ι → ℕ) (ha : 1 ≤ a) (c k : ℕ) :
    (code addr a c k fs).len ≤ charge addr a c k fs := by
  induction fs generalizing k with
  | nil => exact le_rfl
  | cons f fs ih =>
    rw [code,Code.len,charge]
    exact Nat.add_le_add (f.lenLe addr ha _ _) (ih _)

theorem cubic (fs : List (Formula ι)) (addr : ι → ℕ) (c k : ℕ) :
    Cubic (fun a ↦ charge addr a c k fs) := by
  induction fs generalizing k with
  | nil => exact Cubic.const 1
  | cons f fs ih => exact (f.cubic addr c k).add (ih _)

theorem run (fs : List (Formula ι)) (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr v k M) (hv : valid v fs)
    (hb : ∀ i, Width.Small (D*precision N) (v i))
    (hk : 9 ≤ k) (hm : k+depth fs ≤ N) (hc : scale D fs + 3 ≤ c) :
    ∃ t T b, Run m (code addr a c k fs) s M t T b ∧ b ≤ charge addr a c k fs ∧
      Ready m N t T ∧ results T k (fs.map (Formula.eval v)) ∧
      ∀ i ≥ 9, i < k ∨ k+depth fs ≤ i → T i = M i := by
  induction fs generalizing k s M with
  | nil =>
    exact ⟨_,_,_,.cpu (.one ..),le_rfl,⟨⟨h.regs.shift,h.regs.mask,h.regs.base⟩,h.tables⟩,
      True.intro,fun _ _ _ ↦ rfl⟩
  | cons f fs ih =>
    rw [depth] at hm
    rw [scale] at hc
    obtain ⟨t,T,b,hu,hb',ht,he,hf⟩ := f.run g h hi hv.1 hb hk (by omega) (by omega)
    have hi' : Inputs addr v (k+1) T :=
      hi.keep (by omega) (fun i hi hj ↦ hf i hi (Or.inl hj))
    obtain ⟨u,U,d,hu',hd,ht',he',hf'⟩ :=
      ih ht hi' hv.2 (by omega) (by omega) (by omega)
    have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
    have hw := g.room (Nat.mul_lt_mul_of_pos_right (show f.scale D < c by omega) hp)
    rw [code,charge,List.map_cons,depth]
    refine ⟨_,_,_,hu.seq hu',Nat.add_le_add hb' hd,ht',⟨?_,he'⟩,?_⟩
    · rw [hf' k hk (Or.inl (by omega)),he]
      exact decoded (f.small hb hp hv.1) (by omega)
    · intro i hi hj
      rw [hf' i hi (by omega),hf i hi (by omega)]

end Cells.Batch

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
