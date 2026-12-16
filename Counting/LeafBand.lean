import LeafFar
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
def selected (N s l n : ℕ) := (Ioc l (l+n)).filter fun b => poleDigit N (leafKey N s l) (b-l)
def nearby (N s l b : ℕ) :=
  (basePoint N (leafKey N s l) (b-l)).re + tag (angle N s) l +
    (round (angle N s):ℝ)*((b:ℝ)-l)

theorem widthSmall (N : ℕ) : leafH N+leafG N ≤ width N ∧ width N < 1/2 := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hr' : 0 < growthR N := by linarith
  have hw : width N = 2*leafH N := by unfold width leafH; ring
  rw [hw]
  constructor
  · have hh := div_le_self (hPositive N).le (show 1 ≤ 16*growthR N by linarith)
    unfold leafG; linarith
  · unfold leafH; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; nlinarith

theorem roundedAt {x : ℝ} {a : ℤ} (h : |x-a| ≤ width N) : round x = a := by
  rw [round_eq,Int.floor_eq_iff]
  constructor <;> linarith [abs_le.mp h,(widthSmall N).2]

theorem nearId (s : ℕ) (hl : l ≤ b) (N : ℕ) :
    nearby N s l b - liftLeaf N s l (b-l) = residual N (leafKey N s l) (b-l) := by
  unfold nearby liftLeaf residual
  push_cast [Nat.cast_sub hl]
  ring

theorem nearTag (hn : n ≤ leafM N) (hb : b ∈ selected N s l n) :
    band (angle N s) (width N) b ∧
    nearby N s l b - tag (angle N s) b = residual N (leafKey N s l) (b-l) := by
  obtain ⟨hb',hp⟩ := mem_filter.mp hb
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hb'
  have he := leafDrift s l (show b-l ≤ leafM N by omega)
  rw [Nat.add_sub_of_le hl.le] at he
  unfold poleDigit at hp
  have hh : |angle N s*b - liftLeaf N s l (b-l)| ≤ width N := by
    apply le_trans _ (widthSmall N).1
    rw [abs_le]
    constructor <;> linarith [abs_le.mp he,abs_le.mp hp]
  unfold band tag
  rw [roundedAt hh]
  exact ⟨hh,nearId s hl.le N⟩

theorem nearBack (hn : n ≤ leafM N) (h : b ∈ Ioc l (l+n)) {a : ℤ}
    (ha : |nearby N s l b-a| ≤ leafH N) :
    b ∈ selected N s l n ∧ tag (angle N s) b = a := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  have he := leafDrift s l (show b-l ≤ leafM N by omega)
  rw [Nat.add_sub_of_le hl.le,← nearId s hl.le] at he
  refine ⟨mem_filter.mpr ⟨h,?_⟩,roundedAt (N := N) ?_⟩
  · let z := a-tag (angle N s) l-round (angle N s)*((b-l:ℕ):ℤ)
    have hz : (basePoint N (leafKey N s l) (b-l)).re-z = nearby N s l b-a := by
      unfold z nearby
      push_cast [Nat.cast_sub hl.le]
      ring
    rw [← hz] at ha
    unfold poleDigit residual centerLift
    rw [roundedAt (ha.trans (by linarith [(widthSmall N).1,gPositive N] : leafH N ≤ width N))]
    exact ha
  · apply le_trans _ (widthSmall N).1
    rw [abs_le]
    constructor <;> linarith [abs_le.mp he,abs_le.mp ha]

theorem nearAffine (N s : ℕ) (hl : l ≤ b) :
    nearby N s l b = nearby N s l l +
      ((leafUnpack N (leafKey N s l).2).re/leafM N + round (angle N s))*((b:ℝ)-l) := by
  simp only [nearby,basePoint,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    rel,Nat.cast_sub hl,Nat.sub_self,Nat.cast_zero]
  ring

end Rectangles.Analysis.Line
