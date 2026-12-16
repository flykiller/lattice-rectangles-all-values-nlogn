import Corners

namespace Rectangles.Geometry
open Finset

abbrev Spec := Pair × Pair
def Legal (s : Spec) :=
  0 < s.1.1 ∧ gcdP s.1 = 1 ∧ 0 < s.2.1 ∧ 0 < s.2.2
def frame (s : Spec) : Frame := (dil s.2.1 s.1,dil s.2.2 s.1)
def params (f : Frame) : Spec := (red f.1,gcdP f.1,gcdP f.2)
def cost (n : ℕ) (s : Spec) : ℤ :=
  ((n-m s.1 s.2 : ℕ) : ℤ) * ((n-m s.1 s.2.swap : ℕ) : ℤ)

theorem primScale {p : Pair} (hp : gcdP p = 1) (d : ℕ) :
    gcdP (dil d p) = d := by
  unfold gcdP at hp
  simp [dil,gcdP,Nat.gcd_mul_left,hp]

theorem paramsFrame {s : Spec} (hs : Legal s) : params (frame s) = s := by
  obtain ⟨_,hg,hx,_⟩ := hs
  rw [params,frame]
  simp only [redDil _ hg _ hx,primScale hg,Prod.mk.eta]

theorem frameValid {s : Spec} (hs : Legal s) : Valid (frame s) := by
  obtain ⟨ha,_,hx,hy⟩ := hs
  simp only [Valid,frame,dil]
  exact ⟨Nat.mul_pos hx ha,Nat.mul_pos hy ha,by ring⟩

theorem redPositive {u : Pair} (h : 0 < u.1) :
    0 < gcdP u ∧ 0 < (red u).1 ∧ gcdP (red u) = 1 := by
  have hg : 0 < gcdP u := Nat.gcd_pos_of_pos_left _ h
  exact ⟨hg,Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left _ _)) hg,
    Nat.gcd_div_gcd_div_gcd_of_pos_left h⟩

theorem primitiveSlope {p q : Pair}
    (hp : 0 < p.1) (gp : gcdP p = 1) (gq : gcdP q = 1)
    (e : p.1*q.2 = p.2*q.1) : p = q := by
  have cp : p.1.Coprime p.2 := gp
  have cq : q.1.Coprime q.2 := gq
  have d1 := cp.dvd_of_dvd_mul_left (show p.1 ∣ p.2*q.1 by rw [← e]; exact Nat.dvd_mul_right _ _)
  have d2 := cq.dvd_of_dvd_mul_right (show q.1 ∣ p.1*q.2 by rw [e]; exact Nat.dvd_mul_left _ _)
  have h := Nat.dvd_antisymm d1 d2
  exact Prod.ext h (Nat.eq_of_mul_eq_mul_left hp (by rw [e,h,mul_comm]))

theorem normalize {f : Frame} (hf : Valid f) :
    Legal (params f) ∧ frame (params f) = f := by
  obtain ⟨hx,ha,hg⟩ := redPositive hf.1
  obtain ⟨hy,_,hh⟩ := redPositive hf.2.1
  have he : (red f.1).1*(red f.2).2 = (red f.1).2*(red f.2).1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hx hy)
    have h := hf.2.2
    have e1 : gcdP f.1 * (red f.1).1 = f.1.1 := congrArg Prod.fst (restore f.1)
    have e2 : gcdP f.1 * (red f.1).2 = f.1.2 := congrArg Prod.snd (restore f.1)
    have e3 : gcdP f.2 * (red f.2).1 = f.2.1 := congrArg Prod.fst (restore f.2)
    have e4 : gcdP f.2 * (red f.2).2 = f.2.2 := congrArg Prod.snd (restore f.2)
    rw [mul_mul_mul_comm,e1,e4,mul_mul_mul_comm (gcdP f.1),e2,e3,h]
  have h := primitiveSlope ha hg hh he
  refine ⟨⟨ha,hg,hx,hy⟩,?_⟩
  simp only [params,frame,restore,h]
  exact Prod.ext (h ▸ restore f.1) rfl

theorem dimensions (s : Spec) :
    width (frame s) = m s.1 s.2 ∧ height (frame s) = m s.1 s.2.swap := by
  simp only [width,height,frame,dil,m,Prod.swap]
  constructor <;> ring

theorem placesCost (n : ℕ) (s : Spec) :
    ((places n (frame s)).card : ℤ) = cost n s := by
  simp only [places,cost,card_product,card_range,(dimensions s).1,(dimensions s).2,
    Nat.cast_mul]

abbrev Record := (_s : Spec) × Pair
def paint (x : Record) := draw (frame x.1) x.2

/-- It suffices to cover all shapes that fit. Extra shapes have no translations. -/
theorem geometricSum {n : ℕ} (S : Finset Spec) (legal : ∀ s ∈ S, Legal s)
    (cover : ∀ s, Legal s → m s.1 s.2 < n → m s.1 s.2.swap < n → s ∈ S) :
    ((rectangles n).card : ℤ) = ∑ s ∈ S, cost n s := by
  let R : Finset Record := S.sigma fun s => places n (frame s)
  have hm : ∀ x ∈ R, paint x ∈ rectangles n := by
    intro x hx
    obtain ⟨hs,ht⟩ := mem_sigma.mp hx
    have hf := frameValid (legal _ hs)
    exact memRectangles.mpr ⟨⟨(fits _ _ _).mpr ht,drawCard hf _⟩,drawRect hf _⟩
  have hi : Set.InjOn paint (R : Set Record) := by
    rintro ⟨s,t⟩ hs ⟨v,u⟩ hv e
    have ls : Legal s := legal _ (mem_sigma.mp hs).1
    have lv : Legal v := legal _ (mem_sigma.mp hv).1
    obtain ⟨h1,h2⟩ := drawUnique (frameValid ls) (frameValid lv) (t := t) (u := u) e
    have he := (paramsFrame ls).symm.trans ((congrArg params h1).trans (paramsFrame lv))
    subst v u
    rfl
  have he : rectangles n = R.image paint := by
    ext V
    rw [mem_image]
    constructor
    · intro hV
      obtain ⟨⟨hv,_⟩,hr⟩ := memRectangles.mp hV
      obtain ⟨f,t,hf,rfl⟩ := representation hr
      obtain ⟨hs,hs'⟩ := normalize hf
      have ht := (fits n f t).mp hv
      have hp := ht
      rw [← hs',places,mem_product,mem_range,mem_range,
        (dimensions _).1,(dimensions _).2] at hp
      refine ⟨⟨params f,t⟩,mem_sigma.mpr ⟨cover (params f) hs (by omega) (by omega),?_⟩,?_⟩
      · simpa only [hs'] using ht
      · simp only [paint,hs']
    · rintro ⟨x,hx,rfl⟩
      exact hm x hx
  rw [he,card_image_of_injOn hi]
  simp only [R,card_sigma,Nat.cast_sum,placesCost]

#print axioms normalize
#print axioms geometricSum
end Rectangles.Geometry
