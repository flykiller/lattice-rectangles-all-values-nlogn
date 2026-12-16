import SampleCell
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
set_option maxRecDepth 8192
open scoped Classical
open Far Safe Real Finset
variable {N s m l r a : ℕ} {u : ℝ}
theorem nearPhase (hcl : closeTo N s m u) (hr : r ≤ N.sqrt)
    (hh : (uniformPlan N m).H ≤ 1/(512*growthR N))
    (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N)) (hi : a ∈ rest N s m l r) :
    ‖phaseAt N u a (tag (middle N s m) a)‖ ≤ 1/(16*growthR N) := by
  have hp : 0 < growthR N := by unfold growthR; positivity
  have hd : 0 ≤ depth N := by unfold depth; positivity
  have ha := mul_le_mul_of_nonneg_right
    (show (a:ℝ) ≤ r by exact_mod_cast (mem_Ioc.mp (memRest.mp hi).1).2) hd
  have ht : |turns N u a - tag (middle N s m) a| ≤ 1/(256*growthR N) := by
    have hc := hcl _ ((mem_Ioc.mp (memRest.mp hi).1).2.trans hr)
    rw [← middleEq,abs_sub_comm] at hc
    have he := (memRest.mp hi).2
    have hx : 1/(256*growthR N) = 2*(1/(512*growthR N)) := by field_simp; ring
    exact (abs_sub_le _ (middle N s m*a) _).trans (by linarith [abs_nonneg (middle N s m*a - tag (middle N s m) a)])
  rw [phaseAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_mul _ (2*π),abs_of_pos (by positivity : 0 < 2*π),
    abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)*depth N)]
  have hy := mul_le_mul ht (by linarith [pi_lt_d4] : 2*π ≤ 8) (by positivity) (by positivity)
  have hz : 1/(32*growthR N)+1/(256*growthR N)*8 = 1/(16*growthR N) := by field_simp; ring
  exact (add_le_add (ha.trans hu) hy).trans_eq hz
def flatRead (N s m l r : ℕ) (u : ℝ) (w p : Bool) :=
  let S := rest N s m l r
  match tryRow (middle N s m) S with
  | [] => if h : S.Nonempty then targetRow N u w p (S.min' h) else 0
  | row::_ => arrayRow N u w p row

theorem flatError (hcl : closeTo N s m u) (hfast : 2^32 ≤ N) (hr : r ≤ N.sqrt) (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (hlen : r-l ≤ 2*rad N*m) (hf : flatTile N s m l r)
    (hh : (uniformPlan N m).H ≤ 1/(512*growthR N))
    (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N)) (w p : Bool) :
    let S := rest N s m l r
    ‖flatRead N s m l r u w p - ∑ i ∈ S, targetRow N u w p i‖ ≤
      S.card*(tolerance N u/N.sqrt) := by
  have hN : 2 ≤ N := by omega
  intro S
  by_cases hn : 1 < S.card
  · obtain ⟨a,b,c,h⟩ := extremesExist S hn
    obtain ⟨δ,_,hs⟩ := closedRest (show (rest N s m l r).Nonempty from ⟨a,h.lo⟩)
    have hx := h
    change S = _ at hs
    rw [hs] at hx
    obtain ⟨hsup,hi,ht⟩ := onLine hx (fun i hi =>
      flatDet hm hk hlen hf h.lo h.hi (show i ∈ S by rwa [hs]))
    rw [← hs] at hsup
    have hg : good N u (extract (middle N s m) a b c) := by
      refine ⟨(by have := (mem_Ioc.mp (memRest.mp h.lo).1).1; change 0 < a; omega),
        Nat.sub_pos_of_lt h.lt,?_,nearPhase hcl hr hh hu h.lo,?_⟩
      · rw [hi]
        exact (mem_Ioc.mp (memRest.mp h.hi).1).2.trans hr
      · rw [affine,hi,ht]
        exact nearPhase hcl hr hh hu h.hi
    have he := rowBound hfast w p hg
    rw [hsup,← arrayRowEq hN hg w p] at he
    unfold flatRead
    dsimp only
    rw [detectAny (t:=middle N s m) h]
    exact he
  · have hs : S.card ≤ 1 := by omega
    have he : flatRead N s m l r u w p = ∑ i ∈ S, targetRow N u w p i := by
      unfold flatRead
      dsimp only
      rw [smallRow _ _ hs]
      dsimp only
      split
      · rename_i h
        exact (sum_eq_single_of_mem (S.min' h) (min'_mem S h)
          (fun i hi hne => (hne (card_le_one.mp hs _ hi _ (min'_mem S h))).elim)).symm
      · rename_i h
        rw [show S = ∅ from not_nonempty_iff_eq_empty.mp h,sum_empty]
    rw [he,sub_self,norm_zero]
    have := tolPos N u
    positivity

end Rectangles.Analysis.Line.Nodal
