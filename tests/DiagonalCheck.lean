import Corners
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- The independent point-pair count of Appendix H.2, for every grid size.
   A segment is an unordered pair of vertices. Its key is the doubled
   midpoint and squared length. Two different segments in one class
   determine a unique four-element subset and conversely. -/
namespace Rectangles.Geometry.Diagonals
open Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev Key := ℕ × ℕ × ℤ
def sx (s : Vertices) := ∑ v ∈ s, v.1
def sy (s : Vertices) := ∑ v ∈ s, v.2

def key (s : Vertices) : Key :=
  (sx s, sy s, 2*(∑ v ∈ s, ((v.1:ℤ)^2 + (v.2:ℤ)^2)) - (sx s:ℤ)^2 - (sy s:ℤ)^2)

def segments (n : ℕ) := (gridPoints n).powersetCard 2
def bucket (n : ℕ) (k : Key) := (segments n).filter fun s => key s = k
def choices (n : ℕ) (k : Key) := (bucket n k).powersetCard 2
def vertices (Q : Finset Vertices) := Q.biUnion id

variable {A B C D : Pair} {s t : Vertices} {n : ℕ} {k l : Key} {Q R : Finset Vertices}

theorem pairKey (h : A ≠ B) :
    key {A,B} = (A.1+B.1,A.2+B.2, ((B.1:ℤ)-A.1)^2 + ((B.2:ℤ)-A.2)^2) := by
  simp [key,sx,sy,h]
  ring

theorem corner (had : A ≠ D) (hbc : B ≠ C) (hab : A ≠ B) (hac : A ≠ C) :
    Corner A B C D ↔ key {A,D} = key {B,C} := by
  rw [pairKey had,pairKey hbc]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,hx,hy,ho⟩
    refine ⟨hx,hy,?_⟩
    rw [show (D.1:ℤ) = B.1+C.1-A.1 by omega, show (D.2:ℤ) = B.2+C.2-A.2 by omega]
    unfold perpendicular at ho
    linear_combination 4 * ho
  · rintro ⟨hx,hy,he⟩
    refine ⟨hab,hac,hx,hy,?_⟩
    rw [show (D.1:ℤ) = B.1+C.1-A.1 by omega, show (D.2:ℤ) = B.2+C.2-A.2 by omega] at he
    unfold perpendicular
    have hz : 4 * (((B.1:ℤ)-A.1)*(C.1-A.1) + ((B.2:ℤ)-A.2)*(C.2-A.2)) = 0 := by
      linear_combination he
    omega

theorem info (h : s ∈ bucket n k) :
    s ⊆ gridPoints n ∧ s.card = 2 ∧ key s = k :=
  let b := mem_filter.mp h
  let c := mem_powersetCard.mp b.1
  ⟨c.1,c.2,b.2⟩

theorem atPoint (h : s.card = 2) (ha : A ∈ s) :
    ∃ B, A ≠ B ∧ s = {A,B} := by
  obtain ⟨B,C,hbc,rfl⟩ := card_eq_two.mp h
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨C,hbc,rfl⟩
  · exact ⟨B,hbc.symm,pair_comm _ _⟩

theorem meeting (hs : s ∈ bucket n k) (ht : t ∈ bucket n l)
    (hx : k.1 = l.1) (hy : k.2.1 = l.2.1) (ha : A ∈ s) (hb : A ∈ t) : s = t := by
  obtain ⟨B,hb',rfl⟩ := atPoint (info hs).2.1 ha
  obtain ⟨C,hc',rfl⟩ := atPoint (info ht).2.1 hb
  rw [← (info hs).2.2, ← (info ht).2.2, pairKey hb', pairKey hc'] at hx hy
  dsimp only at hx hy
  rw [show B = C from Prod.ext (by omega) (by omega)]

theorem joinPair : vertices {s,t} = s ∪ t := by
  ext a
  simp [vertices]

theorem describe (h : Q ∈ choices n k) :
    vertices Q ∈ rectangles n ∧ sx (vertices Q) = 2*k.1 ∧ sy (vertices Q) = 2*k.2.1 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
  obtain ⟨s,t,ne,rfl⟩ := card_eq_two.mp hc
  have hs' := hs (mem_insert_self s {t})
  have ht' := hs (mem_insert_of_mem (mem_singleton_self t))
  obtain ⟨gs,cs,ks⟩ := info hs'
  obtain ⟨gt,ct,kt⟩ := info ht'
  have dis : Disjoint s t := disjoint_left.mpr fun _ ha hb => ne (meeting hs' ht' rfl rfl ha hb)
  rw [joinPair]
  constructor
  · refine memRectangles.mpr ⟨⟨union_subset gs gt, by rw [card_union_of_disjoint dis,cs,ct]⟩,?_⟩
    obtain ⟨A,D,had,rfl⟩ := card_eq_two.mp cs
    obtain ⟨B,C,hbc,rfl⟩ := card_eq_two.mp ct
    have hab : A ≠ B := by
      rintro rfl
      exact disjoint_left.mp dis (mem_insert_self _ _) (mem_insert_self _ _)
    have hac : A ≠ C := by
      rintro rfl
      exact disjoint_left.mp dis (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    exact ⟨A,B,C,D,by ext; simp [four,or_comm,or_left_comm],
      (corner had hbc hab hac).mpr (ks.trans kt.symm)⟩
  · have a : sx s = k.1 := congrArg Prod.fst ks
    have b : sx t = k.1 := congrArg Prod.fst kt
    have c : sy s = k.2.1 := congrArg (fun q : Key => q.2.1) ks
    have d : sy t = k.2.1 := congrArg (fun q : Key => q.2.1) kt
    unfold sx sy at *
    rw [sum_union dis,sum_union dis,a,b,c,d, two_mul,two_mul]
    exact ⟨rfl,rfl⟩

theorem unique (hq : Q ∈ choices n k) (hr : R ∈ choices n l)
    (e : vertices Q = vertices R) : Q = R := by
  obtain ⟨_,qx,qy⟩ := describe hq
  obtain ⟨_,rx,ry⟩ := describe hr
  rw [e] at qx qy
  obtain ⟨uq,cq⟩ := mem_powersetCard.mp hq
  obtain ⟨ur,cr⟩ := mem_powersetCard.mp hr
  apply eq_of_subset_of_card_le _ (by omega)
  intro s hs
  have cs := (info (uq hs)).2.1
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < s.card by omega)
  have he : A ∈ vertices R := e ▸ (mem_biUnion.mpr ⟨s,hs,ha⟩ : A ∈ vertices Q)
  obtain ⟨t,ht,hat⟩ := mem_biUnion.mp he
  rw [meeting (uq hs) (ur ht) (by omega) (by omega) ha hat]
  exact ht

theorem recover (h : s ∈ rectangles n) :
    ∃ k ∈ (segments n).image key, ∃ Q ∈ choices n k, vertices Q = s := by
  obtain ⟨⟨hs,cs⟩,A,B,C,D,rfl,hc⟩ := memRectangles.mp h
  have had : A ≠ D := by
    rintro rfl
    have hm : A ∈ ({B,C,A} : Vertices) := by simp
    rw [four, insert_eq_of_mem hm] at cs
    have := card_le_three (a := B) (b := C) (c := A)
    omega
  have hbc : B ≠ C := by
    rintro rfl
    rw [four, insert_idem] at cs
    have := card_le_three (a := A) (b := B) (c := D)
    omega
  have he := (corner had hbc hc.side₁ hc.side₂).mp hc
  have hs₁ : ({A,D} : Vertices) ⊆ four A B C D := by simp [four]
  have hs₂ : ({B,C} : Vertices) ⊆ four A B C D := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [four]
  have ea : ({A,D} : Vertices) ∈ segments n :=
    mem_powersetCard.mpr ⟨hs₁.trans hs,by simp [had]⟩
  have eb : ({B,C} : Vertices) ∈ segments n :=
    mem_powersetCard.mpr ⟨hs₂.trans hs,by simp [hbc]⟩
  have ne : ({A,D} : Vertices) ≠ {B,C} := by
    intro ht
    have hm : A ∈ ({B,C} : Vertices) := ht ▸ mem_insert_self _ _
    simp [hc.side₁,hc.side₂] at hm
  refine ⟨_,mem_image_of_mem key ea,{{A,D},{B,C}},?_,?_⟩
  · apply mem_powersetCard.mpr
    refine ⟨?_,by simp [ne]⟩
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact mem_filter.mpr ⟨ea,rfl⟩
    · exact mem_filter.mpr ⟨eb,he.symm⟩
  · rw [joinPair]
    ext v
    simp [four,or_comm,or_left_comm]

/-- At each doubled midpoint and squared distance choose two different
    unoriented segments. Every rectangle is counted exactly once. -/
theorem count (n : ℕ) :
    (rectangles n).card =
      ∑ k ∈ (segments n).image key, (bucket n k).card.choose 2 := by
  have e : ∀ k, (bucket n k).card.choose 2 = (choices n k).card := fun _ =>
    (card_powersetCard _ _).symm
  simp_rw [e]
  rw [← card_sigma (σ := fun _ => Finset Vertices)]
  symm
  apply card_bij (fun q _ => vertices q.2)
  · intro q hq
    exact (describe (mem_sigma.mp hq).2).1
  · rintro ⟨k,Q⟩ hq ⟨l,R⟩ hr equal
    have a : Q ∈ choices n k := (mem_sigma.mp hq).2
    have b : R ∈ choices n l := (mem_sigma.mp hr).2
    have qr := unique a b equal
    subst R
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < Q.card by rw [(mem_powersetCard.mp a).2]; decide)
    have kl : k = l :=
      (info ((mem_powersetCard.mp a).1 hs)).2.2.symm.trans
      (info ((mem_powersetCard.mp b).1 hs)).2.2
    subst l
    rfl
  · intro s hs
    obtain ⟨k,hk,Q,hQ,h⟩ := recover hs
    exact ⟨⟨k,Q⟩,mem_sigma.mpr ⟨hk,hQ⟩,h⟩

#print axioms count

end Rectangles.Geometry.Diagonals
