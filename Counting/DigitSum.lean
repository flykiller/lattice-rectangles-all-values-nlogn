import DigitBasePoint
import WeightClip
import DigitCore

namespace Rectangles.Analysis.Digits
open Line Line.Fixed Line.ZTransform Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {α : Type}

def combine (l : List α) (f : α → Code) : Code :=
  ⟨(l.map fun i => (f i).bound).sum, fun B =>
    let g := extra l.length
    shrink (2^g) ((l.map fun i => (f i).eval (B+g)).sum)⟩

def power (a : Code) : ℕ → Code
  | 0 => num 1
  | n+1 => limit (mul (power a n) a) 1

def win (N i : ℕ) : Code := ⟨1,fun B => ((WindowDigits.clipped N B).getD i 0,0)⟩
def packed (a b : Code) := add a (mul b imag)

noncomputable section
variable {a b : Code} {x y : ℂ} {N i : ℕ}

theorem combined {l : List α} {f : α → Code} {v : α → ℂ}
    (h : ∀ i ∈ l, Good (f i) (v i)) : Good (combine l f) (l.map v).sum := by
  have aux (B : ℕ) : ‖(l.map v).sum‖ ≤ ((l.map fun i => (f i).bound).sum:ℕ) ∧
      ‖unpack B ((l.map fun i => (f i).eval B).sum) - (l.map v).sum‖ ≤
        (l.length:ℝ)*stepSize B := by
    induction l with
    | nil => simp [unpackZero]
    | cons i l ih =>
      have hi := h i (by simp)
      obtain ⟨hl,he⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,unpackAdd]
      refine ⟨(norm_add_le _ _).trans (add_le_add hi.bounded hl),?_⟩
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add (hi.accurate _) he).trans_eq (by ring))
  refine ⟨(aux 0).1,fun B => ?_⟩
  simp only [combine,shrinkEq B]
  exact rounded B ((aux _).2.trans (extraStep B _))

theorem summed {l : List α} {s : Finset α} {f : α → Code} {v : α → ℂ}
    [DecidableEq α] (hl : l.Nodup) (hs : l.toFinset = s)
    (h : ∀ i ∈ s, Good (f i) (v i)) : Good (combine l f) (∑ i ∈ s, v i) := by
  subst s
  rw [List.sum_toFinset _ hl]
  exact combined (fun i hi => h i (List.mem_toFinset.mpr hi))

theorem Good.pow (h : Good a x) (hx : ‖x‖ ≤ 1) (n : ℕ) : Good (power a n) (x^n) := by
  induction n with
  | zero => simpa [power] using (goodNum 1)
  | succ n ih =>
    rw [power,pow_succ]
    exact ⟨by simpa only [limit,Nat.cast_one,← pow_succ,norm_pow] using pow_le_one₀ (norm_nonneg _) hx (n:=n+1),
      (ih.product h).accurate⟩

theorem goodWin (hn : 2 ≤ N) (hi : i < N.sqrt) : Good (win N i) (weights N i:ℂ) := by
  obtain ⟨h0,h1⟩ := actualWeights N (by omega)
  refine ⟨?_,fun B => ?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h0 i)]
    simp only [win,Nat.cast_one]
    exact (single_le_sum (f:=weights N) (fun j _ => h0 j) (mem_range.mpr hi)).trans_eq h1
  · have he : unpack B ((win N i).eval B) =
        ((↑((WindowDigits.clipped N B).getD i 0)/2^B:ℝ):ℂ) := by
      apply Complex.ext <;> simp only [win,unpack,Int.cast_zero,zero_div,Complex.ofReal_re,Complex.ofReal_im]
    rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact WindowDigits.clipAccurate hn B hi

theorem Good.pack (h : Good a x) (q : Good b y) : Good (packed a b) (Analysis.pack x y) :=
  h.plus (q.product goodImag)

end
end Rectangles.Analysis.Digits
