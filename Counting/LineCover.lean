import LineRest
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r a b c : ℕ}

def whole (N : ℕ) : Plan := fun s S => tryRow (angle N s) S

theorem nearPhase (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (hm : 0 < m)
    (hh : (uniformPlan N m).H ≤ 1/(512*growthR N))
    (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N)) (hi : a ∈ rest N s m l r) :
    ‖phaseAt N s a (tag (middle N s m) a)‖ ≤ 1/(16*growthR N) := by
  have hp : 0 < growthR N := by unfold growthR; positivity
  have hd : 0 ≤ depth N := by unfold depth; positivity
  have ha := mul_le_mul_of_nonneg_right
    (show (a:ℝ) ≤ r by exact_mod_cast (mem_Ioc.mp (memRest.mp hi).1).2) hd
  have ht := (restSmallPhase hN hr hm hh hi).2
  rw [phaseAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_mul _ (2*π),abs_of_pos (by positivity : 0 < 2*π),
    abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)*depth N)]
  have hy := mul_le_mul ht (by linarith [pi_lt_d4] : 2*π ≤ 8) (by positivity) (by positivity)
  have hz : 1/(32*growthR N)+1/(256*growthR N)*8 = 1/(16*growthR N) := by field_simp; ring
  exact (add_le_add (ha.trans hu) hy).trans_eq hz

theorem detectAny {S : Finset ℕ} {t : ℝ} (h : Extremes (S) a b c) :
    tryRow t (S) = [extract t a b c] := by
  have hn : S.Nonempty := ⟨a,h.lo⟩
  have h1 : S.min' hn = a := le_antisymm (min'_le _ _ h.lo) (h.bounds _ (min'_mem _ _)).1
  have h2 : S.max' hn = c := le_antisymm (h.bounds _ (max'_mem _ _)).2 (le_max' _ _ h.hi)
  have he : b ∈ S.erase a := mem_erase.mpr ⟨h.lt.ne',h.next⟩
  have he' : (S.erase a).Nonempty := ⟨b,he⟩
  have h3 : (S.erase a).min' he' = b := by
    refine le_antisymm (min'_le _ _ he) ?_
    have hm := mem_erase.mp (min'_mem _ he')
    exact h.second _ hm.2 (lt_of_le_of_ne (h.bounds _ hm.2).1 hm.1.symm)
  change tryRow t S = _
  rw [tryRow,dite_eq_left hn]
  dsimp only
  simp only [h1,h2,dite_eq_left he',h3]

theorem coverRest (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (hm : 0 < m)
    (hh : (uniformPlan N m).H ≤ 1/(512*growthR N))
    (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N))
    (hbig : 12*((r:ℝ)-l)*(uniformPlan N m).H < ((rest N s m l r).card:ℝ))
    (hcount : 1 < (rest N s m l r).card) :
    ∃ row, whole N s (rest N s m l r) = [row] ∧ good N s row ∧
      support row = rest N s m l r ∧ ∀ w p,
      evaluateRows N s w p (whole N s (rest N s m l r)) (rest N s m l r) =
        arrayRow N s w p row := by
  obtain ⟨a,b,c,h⟩ := extremesExist _ hcount
  obtain ⟨δ,hd,hs⟩ := closedRest (card_pos.mp (by omega : 0 < (rest N s m l r).card))
  have hx := h
  rw [hs] at hx
  rcases stripBox hx with ⟨hsup,hi,ht⟩|⟨B,f,hf,hb,hc⟩
  · rw [← hs] at hsup
    have hg : good N s (extract (middle N s m) a b c) := by
      refine ⟨(by have := (mem_Ioc.mp (memRest.mp h.lo).1).1; change 0 < a; omega),
        Nat.sub_pos_of_lt h.lt,?_,nearPhase hN hr hm hh hu h.lo,?_⟩
      · rw [hi]
        exact (mem_Ioc.mp (memRest.mp h.hi).1).2.trans hr
      · rw [affine,hi,ht]
        exact nearPhase hN hr hm hh hu h.hi
    have he : whole N s (rest N s m l r) = [extract (middle N s m) a b c] := by
      have ha := (restSmallPhase hN hr hm hh h.lo).1
      have hb := (restSmallPhase hN hr hm hh h.next).1
      have ht' : tryRow (angle N s) (rest N s m l r) = [extract (angle N s) a b c] := by
        exact detectAny h
      rw [whole,ht',extract,extract,ha,hb]
    refine ⟨_,he,hg,hsup,fun w p => ?_⟩
    rw [he,evaluateRows,ite_eq_left ⟨hg,by rw [hsup]⟩,hsup,sdiff_self,evaluateRows,show (⊥ : Finset ℕ) = ∅ from rfl,sum_empty,add_zero]
  · have hcard := card_le_card_of_injOn f hb hf
    rw [hs] at hbig
    have hl := (mem_Icc.mp (mem_filter.mp hx.lo).1)
    have hle : ((l+1:ℕ):ℝ) ≤ r := by exact_mod_cast hl.1.trans hl.2
    have hp : 0 < (uniformPlan N m).H := by unfold uniformPlan; dsimp; unfold growthR; positivity
    have h1 := mul_le_mul_of_nonneg_left hd.le (sub_nonneg.mpr hle)
    have h2 : ((strip (middle N s m) δ (l+1) r).card:ℝ) ≤ B.card := by exact_mod_cast hcard
    push_cast at h1 hc
    linarith
def solve (N n : ℕ) := linePathCount (whole N) N n
theorem solveCorrect {n : ℕ} (hn : n ≤ N) :
    solve N n = ((Geometry.rectangles n).card : ℤ) := linePathCountCorrect _ hn
end Rectangles.Analysis.Line
