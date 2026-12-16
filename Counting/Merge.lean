import Link
noncomputable section
namespace Rectangles.Analysis.Far
open Finset Polynomial
open scoped Classical
abbrev Nodes := Fin 37 → ℂ
abbrev Terms := ℕ → ℂ → ℂ
def samples (F : Terms) (C : Finset ℕ) (v : Nodes) := ∑ b ∈ C, (F b ∘ v)
def insertFar (F : Terms) (C B : Finset ℕ) (v : Nodes) :=
  Lagrange.interpolate univ v (samples F C v - samples F B v)
def single (F : Terms) (v : Nodes) (b : ℕ) :=
  Lagrange.interpolate univ v (F b ∘ v)

theorem newTerms (F : Terms) {C B : Finset ℕ} (h : B ⊆ C) (v : Nodes) :
    insertFar F C B v = ∑ b ∈ C \ B, single F v b := by
  unfold insertFar samples single
  rw [← sum_sdiff_eq_sub h,map_sum]

theorem inherited (F : Terms) (C B : Finset ℕ) (v w : Nodes)
    (hv : Function.Injective v) (hw : Function.Injective w) :
    Lagrange.interpolate univ w (fun i => (insertFar F C B v).eval (w i)) =
    insertFar F C B v := by
  symm
  apply Lagrange.eq_interpolate hw.injOn
  exact Lagrange.degree_interpolate_lt _ hv.injOn

def build (F : Terms) (near : ℕ → Finset ℕ) (v : ℕ → Nodes) : ℕ → ℂ[X]
  | 0 => 0
  | i+1 => build F near v i + insertFar F (near i) (near (i+1)) (v i)

def exact (F : Terms) (C : Finset ℕ) (x : ℂ) := ∑ b ∈ C, F b x

theorem mergeBound (F : Terms) (near : ℕ → Finset ℕ) (v : ℕ → Nodes) (x : ℂ)
    (hn : ∀ i, near (i+1) ⊆ near i) {ε : ℝ}
    (h : ∀ i, ∀ b ∈ near i \ near (i+1), ‖(single F (v i) b).eval x - F b x‖ ≤ ε)
    (i : ℕ) :
    ‖(build F near v i).eval x + exact F (near i) x - exact F (near 0) x‖ ≤
      ((near 0).card - ((near i).card:ℝ))*ε := by
  induction i with
  | zero => simp [build]
  | succ i ih =>
    let D := near i \ near (i+1)
    have hd : exact F D x = exact F (near i) x - exact F (near (i+1)) x :=
      sum_sdiff_eq_sub (hn i)
    have hi : ‖(insertFar F (near i) (near (i+1)) (v i)).eval x - exact F D x‖ ≤
        D.card * ε := by
      rw [newTerms F (hn i),eval_finsetSum,exact,← sum_sub_distrib]
      exact (norm_sum_le _ _).trans ((sum_le_sum (h i)).trans_eq (by simp [D]))
    rw [build,eval_add]
    refine le_trans (le_of_eq ?_) ((norm_add_le_of_le ih hi).trans_eq ?_)
    · rw [hd]; congr 1; ring
    · rw [show D.card = _ from card_sdiff_of_subset (hn i),
        Nat.cast_sub (card_le_card (hn i))]
      ring

def weight (v : Nodes) (x : ℂ) :=
  ∑ i, ‖(Lagrange.basis univ v i).eval x‖

theorem residual (F : Terms) (v : Nodes) (b : ℕ) (x : ℂ)
    (hv : Function.Injective v) (p : ℂ[X]) (hp : p.degree < 37)
    {δ : ℝ} (hx : ‖p.eval x - F b x‖ ≤ δ)
    (he : ∀ i, ‖F b (v i) - p.eval (v i)‖ ≤ δ) :
    ‖(single F v b).eval x - F b x‖ ≤ (weight v x + 1)*δ := by
  let r := fun i => p.eval (v i)
  have heq : p = Lagrange.interpolate univ v r :=
    Lagrange.eq_interpolate hv.injOn (by simpa using hp)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.eval x) _).trans ?_
  rw [add_mul,one_mul]
  refine add_le_add ?_ hx
  rw [← eval_sub,single,heq,← map_sub,Lagrange.interpolate_apply,eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  rw [weight,sum_mul]
  apply sum_le_sum
  intro i _
  rw [eval_mul,eval_C,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)

theorem accuracy (F : Terms) (near : ℕ → Finset ℕ) (v : ℕ → Nodes) (x : ℂ)
    (hn : ∀ i, near (i+1) ⊆ near i) {δ : ℝ} (hd : 0 ≤ δ)
    (hv : ∀ i, Function.Injective (v i)) (hw : ∀ i, weight (v i) x ≤ 10)
    (h : ∀ i, ∀ b ∈ near i \ near (i+1), ∃ p : ℂ[X], p.degree < 37 ∧
        ‖p.eval x - F b x‖ ≤ δ ∧ ∀ j, ‖F b (v i j) - p.eval (v i j)‖ ≤ δ)
    (i : ℕ) :
    ‖(build F near v i).eval x + exact F (near i) x - exact F (near 0) x‖ ≤
      ((near 0).card - ((near i).card:ℝ))*(11*δ) := by
  refine mergeBound F near v x hn ?_ i
  intro t b hb
  obtain ⟨p,hp,hx,he⟩ := h t b hb
  exact (residual F _ b x (hv t) p hp hx he).trans
    (mul_le_mul_of_nonneg_right (by linarith [hw t]) hd)

/-- The remaining near contribution may itself be approximate. -/
def Witness (ε : ℝ) (a target : ℂ) : Prop :=
  ∃ (F : Terms) (near : ℕ → Finset ℕ) (v : ℕ → Nodes) (x : ℂ) (i : ℕ) (δ : ℝ),
    (∀ t, near (t+1) ⊆ near t) ∧ 0 ≤ δ ∧
    (∀ t, Function.Injective (v t)) ∧ (∀ t, weight (v t) x ≤ 10) ∧
    (∀ t, ∀ b ∈ near t \ near (t+1), ∃ p : ℂ[X], p.degree < 37 ∧
        ‖p.eval x - F b x‖ ≤ δ ∧ ∀ j, ‖F b (v t j) - p.eval (v t j)‖ ≤ δ) ∧
    target = exact F (near 0) x ∧
    ‖a - ((build F near v i).eval x + exact F (near i) x)‖ +
      ((near 0).card - ((near i).card:ℝ))*(11*δ) ≤ ε

theorem entryError {ε : ℝ} {a b : ℂ} (h : Witness ε a b) : ‖a-b‖ ≤ ε := by
  obtain ⟨F,S,v,x,i,δ,hs,hd,hv,hw,hh,rfl,hb⟩ := h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add le_rfl (accuracy F S v x hs hd hv hw hh i)).trans hb)

open Safe _root_.Rectangles.Analysis.Tree Geometry
set_option maxHeartbeats 1500000 in
theorem mergedCorrect {N n : ℕ} (T : Bank) (hN : 2 ≤ N) (hn : n ≤ N)
    (h : ∀ s < grid N, ∀ f e,
      let a := T s f
      let b := prepare (balanced N) f f f f
      let W := Witness (tolerance N s)
      W (a.top e) (b.top e) ∧ W (a.mid e) (b.mid e) ∧
      W (a.low e) (b.low e) ∧ W (a.tail e) (b.tail e)) :
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (signal N T)) n =
    ((rectangles n).card : ℤ) := by
  refine bankCorrect (T := T) hN ?_ hn
  refine entriesSuffice (T := T) ?_
  intro s hs f
  exact ⟨fun e => entryError (h s hs f e).1,fun e => entryError (h s hs f e).2.1,
    fun e => entryError (h s hs f e).2.2.1,fun e => entryError (h s hs f e).2.2.2⟩
end Rectangles.Analysis.Far
