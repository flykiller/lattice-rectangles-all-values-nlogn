import PrimitiveFrame

namespace Rectangles.Geometry
open Finset

def positivePairs (N : ℕ) := Icc 1 N ×ˢ Icc 1 N
def axis (N : ℕ) : Finset Spec := {(1,0)} ×ˢ positivePairs N
def diagonal (N : ℕ) : Finset Spec :=
  {(1,1)} ×ˢ (positivePairs N).filter (fun q => q.1+q.2 ≤ N)
def strict (N : ℕ) : Finset Spec :=
  ((pairs N).toFinset.filter (fun p => gcdP p = 1)) ×ˢ (pairs N).toFinset
def squareSpec (v : Pair) : Spec := (red v,gcdP v,gcdP v)
def squares (N : ℕ) := (pairs N).toFinset.image squareSpec
def switch (s : Spec) : Spec := (s.1,s.2.swap)
def reflect (s : Spec) : Spec := (s.1.swap,s.2)

def unequal (N : ℕ) := strict N ∪ (strict N).image switch
def shallow (N : ℕ) := squares N ∪ unequal N
def oblique (N : ℕ) := shallow N ∪ (shallow N).image reflect
def catalog (N : ℕ) := (axis N ∪ diagonal N) ∪ oblique N

variable {N : ℕ} {s : Spec}

theorem memAxis : s ∈ axis N ↔ s.1 = (1,0) ∧
    (1 ≤ s.2.1 ∧ s.2.1 ≤ N) ∧ 1 ≤ s.2.2 ∧ s.2.2 ≤ N := by
  simp only [axis,positivePairs,mem_product,mem_singleton,mem_Icc]

theorem memDiagonal : s ∈ diagonal N ↔ s.1 = (1,1) ∧
    ((1 ≤ s.2.1 ∧ s.2.1 ≤ N) ∧ 1 ≤ s.2.2 ∧ s.2.2 ≤ N) ∧ s.2.1+s.2.2 ≤ N := by
  simp only [diagonal,positivePairs,mem_product,mem_singleton,mem_Icc,mem_filter]

theorem memStrict : s ∈ strict N ↔
    ((0 < s.1.2 ∧ s.1.2 < s.1.1 ∧ s.1.1 ≤ N) ∧ gcdP s.1 = 1) ∧
     0 < s.2.2 ∧ s.2.2 < s.2.1 ∧ s.2.1 ≤ N := by
  simp only [strict,mem_product,mem_filter,List.mem_toFinset,memPairs]

theorem legalStrict (h : s ∈ strict N) :
    Legal s ∧ 0 < s.1.2 ∧ s.1.2 < s.1.1 ∧ s.2.2 < s.2.1 := by
  rw [memStrict] at h
  unfold Legal
  omega

theorem legalSquare (h : s ∈ squares N) :
    Legal s ∧ 0 < s.1.2 ∧ s.1.2 < s.1.1 ∧ s.2.2 = s.2.1 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  have hp := List.mem_toFinset.mp hv
  obtain ⟨he,hg⟩ := normRed N v hp
  rw [memPairs] at hp he
  have hd : 0 < gcdP v := Nat.gcd_pos_of_pos_left _ (by omega : 0 < v.1)
  simp only [Legal,squareSpec]
  exact ⟨⟨by omega,hg,hd,hd⟩,he.1,he.2.1,trivial⟩

theorem legalUnequal (h : s ∈ unequal N) :
    Legal s ∧ 0 < s.1.2 ∧ s.1.2 < s.1.1 ∧ s.2.2 ≠ s.2.1 := by
  rcases mem_union.mp h with hs|hs
  · have := legalStrict hs
    exact ⟨this.1,this.2.1,this.2.2.1,this.2.2.2.ne⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    obtain ⟨⟨ha,hg,hx,hy⟩,hb,hc,hd⟩ := legalStrict hv
    exact ⟨⟨ha,hg,hy,hx⟩,hb,hc,hd.ne'⟩

theorem legalShallow (h : s ∈ shallow N) :
    Legal s ∧ 0 < s.1.2 ∧ s.1.2 < s.1.1 := by
  rcases mem_union.mp h with hs|hs
  · obtain ⟨a,b,c,_⟩ := legalSquare hs
    exact ⟨a,b,c⟩
  · obtain ⟨a,b,c,_⟩ := legalUnequal hs
    exact ⟨a,b,c⟩

theorem legalReflect (hs : Legal s) (hb : 0 < s.1.2) : Legal (reflect s) := by
  exact ⟨hb,(Nat.gcd_comm _ _).trans hs.2.1,hs.2.2.1,hs.2.2.2⟩

theorem legalOblique (h : s ∈ oblique N) : Legal s ∧ 0 < s.1.2 ∧ s.1.2 ≠ s.1.1 := by
  rcases mem_union.mp h with hs|hs
  · obtain ⟨a,b,c⟩ := legalShallow hs
    exact ⟨a,b,c.ne⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    obtain ⟨a,b,c⟩ := legalShallow hv
    exact ⟨legalReflect a b,a.1,c.ne'⟩

theorem catalogLegal (N : ℕ) (s : Spec) (h : s ∈ catalog N) : Legal s := by
  rcases mem_union.mp h with hs|hs
  · rcases mem_union.mp hs with ha|hd
    · obtain ⟨he,hx,hy⟩ := memAxis.mp ha
      exact ⟨by rw [he]; decide,by rw [he]; rfl,hx.1,hy.1⟩
    · obtain ⟨he,⟨hx,hy⟩,_⟩ := memDiagonal.mp hd
      exact ⟨by rw [he]; decide,by rw [he]; rfl,hx.1,hy.1⟩
  · exact (legalOblique hs).1

theorem coverShallow (hs : Legal s) (hb : 0 < s.1.2) (ha : s.1.2 < s.1.1)
    (hw : m s.1 s.2 ≤ N) (hh : m s.1 s.2.swap ≤ N) : s ∈ shallow N := by
  obtain ⟨a,g,x,y⟩ := hs
  have ax := Nat.le_mul_of_pos_right s.1.1 x
  have xx := Nat.le_mul_of_pos_left s.2.1 a
  have yy := Nat.le_mul_of_pos_left s.2.2 a
  simp only [m,Prod.swap] at hw hh
  rcases lt_trichotomy s.2.2 s.2.1 with h|h|h
  · exact mem_union_right _ (mem_union_left _ (memStrict.mpr
      ⟨⟨⟨hb,ha,by omega⟩,g⟩,y,h,by omega⟩))
  · have hp : dil s.2.1 s.1 ∈ (pairs N).toFinset := by
      rw [List.mem_toFinset,memPairs]
      simp only [dil]
      exact ⟨Nat.mul_pos x hb,Nat.mul_lt_mul_of_pos_left ha x,by rw [mul_comm]; omega⟩
    refine mem_union_left _ (mem_image.mpr ⟨_,hp,?_⟩)
    simp only [squareSpec,redDil s.1 g _ x,primScale g]
    exact Prod.ext rfl (Prod.ext rfl h.symm)
  · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨switch s,?_,rfl⟩))
    rw [memStrict]
    simp only [switch,Prod.swap]
    exact ⟨⟨⟨hb,ha,by omega⟩,g⟩,x,h,by omega⟩

theorem catalogCover {n N : ℕ} (hn : n ≤ N) (s : Spec) (hs : Legal s)
    (hw : m s.1 s.2 < n) (hh : m s.1 s.2.swap < n) : s ∈ catalog N := by
  have hw' : m s.1 s.2 ≤ N := by omega
  have hh' : m s.1 s.2.swap ≤ N := by omega
  obtain ⟨ha,hg,hx,hy⟩ := hs
  by_cases hb : s.1.2 = 0
  · have he : s.1 = (1,0) := Prod.ext (by simpa [gcdP,hb] using hg) hb
    simp [he,m] at hw hh
    exact mem_union_left _ (mem_union_left _ (memAxis.mpr ⟨he,⟨hx,by omega⟩,hy,by omega⟩))
  rcases lt_trichotomy s.1.2 s.1.1 with h|h|h
  · exact mem_union_right _ (mem_union_left _ (coverShallow ⟨ha,hg,hx,hy⟩
      (by omega) h hw' hh'))
  · have he : s.1 = (1,1) := by
      have hp : s.1.1 = 1 := by simpa [gcdP,h] using hg
      exact Prod.ext hp (h.trans hp)
    simp [he,m] at hw
    exact mem_union_left _ (mem_union_right _ (memDiagonal.mpr
      ⟨he,⟨⟨hx,by omega⟩,hy,by omega⟩,by omega⟩))
  · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨reflect s,?_,rfl⟩))
    apply coverShallow (legalReflect ⟨ha,hg,hx,hy⟩ (by omega)) ha h
    · simpa only [m,Prod.swap,reflect,add_comm] using hh'
    · simpa only [m,Prod.swap,reflect,add_comm] using hw'

theorem catalogCount {n N : ℕ} (hn : n ≤ N) :
    ((rectangles n).card : ℤ) = ∑ s ∈ catalog N, cost n s :=
  geometricSum _ (catalogLegal N) (catalogCover hn)

theorem swapCost (n : ℕ) (s : Spec) :
    cost n (switch s) = cost n s ∧ cost n (reflect s) = cost n s := by
  simp only [cost,m,switch,reflect,Prod.swap]
  constructor
  · rw [mul_comm]
  · rw [add_comm (s.1.2*s.2.1),add_comm (s.1.2*s.2.2),mul_comm]

theorem classSum (n N : ℕ) :
    (∑ s ∈ catalog N, cost n s) =
      (∑ s ∈ axis N, cost n s) + (∑ s ∈ diagonal N, cost n s) +
        (2 * (∑ s ∈ squares N, cost n s) + 4 * (∑ s ∈ strict N, cost n s)) := by
  have h0 : Disjoint (axis N) (diagonal N) := by
    apply disjoint_left.mpr
    intro x h g
    have := (memAxis.mp h).1.symm.trans (memDiagonal.mp g).1
    contradiction
  have h1 : Disjoint (axis N ∪ diagonal N) (oblique N) := by
    apply disjoint_left.mpr
    intro s h g
    obtain ⟨_,hp,hq⟩ := legalOblique g
    rcases mem_union.mp h with e|e
    · rw [(memAxis.mp e).1] at hp; exact lt_irrefl _ hp
    · rw [(memDiagonal.mp e).1] at hq; exact hq rfl
  have h2 : Disjoint (shallow N) ((shallow N).image reflect) := by
    apply disjoint_left.mpr
    intro s h g
    obtain ⟨v,hv,rfl⟩ := mem_image.mp g
    exact not_le_of_gt (legalShallow hv).2.2 (le_of_lt (legalShallow h).2.2)
  have h3 : Disjoint (squares N) (unequal N) := by
    apply disjoint_left.mpr
    intro s h g
    exact (legalUnequal g).2.2.2 (legalSquare h).2.2.2
  have h4 : Disjoint (strict N) ((strict N).image switch) := by
    apply disjoint_left.mpr
    intro s h g
    obtain ⟨v,hv,rfl⟩ := mem_image.mp g
    exact not_le_of_gt (legalStrict hv).2.2.2 (le_of_lt (legalStrict h).2.2.2)
  have hr : Function.Injective reflect := fun _ _ e => congrArg reflect e
  have hs : Function.Injective switch := fun _ _ e => congrArg switch e
  rw [catalog,sum_union h1,sum_union h0,oblique,sum_union h2,sum_image hr.injOn]
  simp_rw [fun s => (swapCost n s).2]
  rw [shallow,sum_union h3,unequal,sum_union h4,sum_image hs.injOn]
  simp_rw [fun s => (swapCost n s).1]
  ring

#print axioms catalogCount
#print axioms classSum
end Rectangles.Geometry
