import FastIndexPath
import SampleTips
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Finset
open scoped Classical
variable {S : Finset ℕ}
def covers (I : Span) (i : ℤ) := I.1 ≤ i ∧ i ≤ I.2
def clip (I : Span) (a b : ℝ) : Span :=
  if 0 < b then (I.1,min I.2 (⌈-a/b⌉-1))
  else if b < 0 then (max I.1 (⌊-a/b⌋+1),I.2)
  else if a < 0 then I else (1,0)

theorem clipEq (I : Span) (a b : ℝ) (i : ℤ) :
    covers (clip I a b) i ↔ covers I i ∧ a+b*i < 0 := by
  unfold clip covers
  split
  · rename_i h
    have he : i < ⌈-a/b⌉ ↔ a+b*i < 0 := by
      rw [Int.lt_ceil,lt_div_iff₀ h]; constructor <;> intro hx <;> linarith
    simp only [← he]; omega
  split
  · rename_i h
    have he : ⌊-a/b⌋ < i ↔ a+b*i < 0 := by
      rw [Int.floor_lt,div_lt_iff_of_neg h]; constructor <;> intro hx <;> linarith
    simp only [← he]; omega
  · have hb : b = 0 := by linarith
    split
    · simp [*]
    · simp [*]; omega

def bounds (p : Path) (l r : ℕ) (t H : ℝ) :=
  let I : Span := (0,p.last)
  let J := clip I (l-(p.x:ℝ)) (-p.dx)
  let K := clip J (p.x-(r:ℝ)-1) p.dx
  let a := t*p.x-p.y
  let b := t*p.dx-p.dy
  clip (clip K (a-H) b) (-a-H) (-b)

theorem boundsEq (p : Path) (l r : ℕ) (t H : ℝ) (i : ℤ) :
    covers (bounds p l r t H) i ↔
      (0 ≤ i ∧ i ≤ p.last) ∧ (l:ℤ) < coord p i ∧ coord p i ≤ r ∧
        |t*coord p i-heightAt p i| < H := by
  have ha : (l:ℝ)-p.x + -(p.dx:ℝ)*i < 0 ↔ (l:ℤ) < coord p i := by
    rw [← Int.cast_lt (R:=ℝ),coord]; push_cast; constructor <;> intro h <;> linarith
  have hb : (p.x:ℝ)-r-1+p.dx*i < 0 ↔ coord p i ≤ r := by
    rw [← Int.lt_add_one_iff,← Int.cast_lt (R:=ℝ),coord]; push_cast
    constructor <;> intro h <;> linarith
  simp only [bounds,clipEq,ha,hb]
  simp only [covers,abs_lt,coord,heightAt]
  push_cast
  constructor
  · rintro ⟨⟨⟨⟨h,h1⟩,h2⟩,h3⟩,h4⟩
    exact ⟨h,h1,h2,by constructor <;> linarith⟩
  · rintro ⟨h,h1,h2,h3,h4⟩
    exact ⟨⟨⟨⟨h,h1⟩,h2⟩,by linarith⟩,by linarith⟩

theorem pathSpec (p : Path) (I : Span)
    (h : ∀ i, i ∈ S ↔ ∃ k, covers I k ∧ (coord p k).toNat = i)
    (hp : ∀ k, covers I k → 0 < coord p k) :
    captures S 0 (pathTips p I) := by
  unfold pathTips
  dsimp only
  split
  · change S = ∅
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩; rw [h] at hi; revert hi; unfold covers; rintro ⟨k,hk,_⟩; omega
  split
  · rename_i hd
    simp only [captures,zero_add]
    ext i
    rw [h,mem_singleton]
    simp only [coord,hd,zero_mul,add_zero]
    exact ⟨fun ⟨_,_,he⟩ => he.symm,fun he => ⟨I.1,by unfold covers; omega,he.symm⟩⟩
  · rename_i hd
    have hw (i : ℕ) (hi : i < lengthI I) : covers I (walk I p.dx i) := by
      unfold lengthI at hi; unfold covers walk; split <;> omega
    apply windowSpec
    · intro i
      rw [h]
      constructor
      · rintro ⟨k,hk,rfl⟩
        unfold covers at hk
        by_cases ht : p.dx < 0
        · refine ⟨(I.2-k).toNat,Nat.zero_le _,by unfold lengthI; omega,?_⟩
          rw [show walk I p.dx (I.2-k).toNat = k by rw [walk,ite_eq_left ht]; omega]
        · refine ⟨(k-I.1).toNat,Nat.zero_le _,by unfold lengthI; omega,?_⟩
          rw [show walk I p.dx (k-I.1).toNat = k by rw [walk,ite_eq_right ht]; omega]
      · rintro ⟨i,_,hi,rfl⟩; exact ⟨_,hw i hi,rfl⟩
    · intro i j _ hij hj
      have hh := hp _ (hw i (hij.trans hj))
      have he : coord p (walk I p.dx i) < coord p (walk I p.dx j) := by
        unfold coord
        apply add_lt_add_right
        unfold walk
        split
        · exact mul_lt_mul_of_neg_left (by omega) (by assumption)
        · exact mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
end Rectangles.Analysis.Line.Nodal
