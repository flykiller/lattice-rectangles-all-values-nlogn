import CacheCount
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
open Polynomial
variable {m a r : ℕ}

theorem chartClip (ha : a ≤ r) (hi : i ≤ a) :
    i ∈ chartSet (tileChart N s m l a) ↔ i ∈ chartSet (tileChart N s m l r) := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    obtain ⟨hg,hl,hr⟩ := (clipIff p).mp hp
    exact mem_image.mpr ⟨p,(clipIff p).mpr ⟨hg,hl,hr.trans (by exact_mod_cast ha)⟩,he⟩
  · intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    obtain ⟨hg,hl,_⟩ := (clipIff p).mp hp
    have hu := Int.toNat_le.mp (show (abscissa (tileChart N s m l r) p).toNat ≤ a from he.le.trans hi)
    exact mem_image.mpr ⟨p,(clipIff p).mpr ⟨hg,hl,hu⟩,he⟩

theorem outsideClip (ha : a ≤ r) (hi : i ≤ a) :
    i ∈ outside N s m l a ↔ i ∈ outside N s m l r := by
  have he : flatTile N s m l a ↔ flatTile N s m l r := Iff.rfl
  have hh : i ≤ r := hi.trans ha
  unfold outside
  by_cases h : flatTile N s m l a
  · simp only [ite_eq_left h,ite_eq_left (he.mp h),rest,kept,farSet,mem_sdiff,mem_filter,mem_Ioc,hi,hh]
  · simp only [ite_eq_right h,ite_eq_right (mt he.mpr h),mem_sdiff,mem_Ioc,hi,hh,chartClip (N:=N) (s:=s)
      (m:=m) (l:=l) ha hi]

def newFar (N s m l a r : ℕ) :=
  Ioc a r \ (if flatTile N s m l r then rest N s m l r else chartSet (tileChart N s m l r))

theorem outsideSplit (hl : l ≤ a) (ha : a ≤ r) :
    outside N s m l r = outside N s m l a ∪ newFar N s m l a r := by
  ext i
  rw [mem_union]
  by_cases hi : i ≤ a
  · rw [outsideClip ha hi]
    simp [newFar,not_lt.mpr hi]
  · have hh : l < i := by omega
    simp [outside,newFar,hi,hh,lt_of_not_ge hi]

def mergeStack : Stack → Stack → Stack
  | [],_ => []
  | _,[] => []
  | (d,P)::xs,(_,Q)::ys => (d,P+Q)::mergeStack xs ys

theorem mergeSpec (N s : ℕ) (w p : Bool) (ds : List ℕ) {S T : Finset ℕ}
    (hd : Disjoint S T) :
    mergeStack (stack N s w p ds S) (stack N s w p ds T) = stack N s w p ds (S ∪ T) := by
  induction ds generalizing S T with
  | nil => rfl
  | cons d ds ih =>
    have hu : kept N s d (S ∪ T) = kept N s d S ∪ kept N s d T := filter_union ..
    have hv : (S ∪ T) \ kept N s d (S ∪ T) = (S \ kept N s d S) ∪ (T \ kept N s d T) := by
      ext i
      simp only [kept,farSet,mem_union,mem_sdiff,mem_filter]
      tauto
    have hx : Disjoint (kept N s d S) (kept N s d T) :=
      hd.mono (filter_subset _ _) (filter_subset _ _)
    rw [hu] at hv
    simp only [stack,mergeStack,hv,hu,polyPart,sum_union hx,map_add,
      ih (hd.mono sdiff_subset sdiff_subset)]

theorem farStep (N s m : ℕ) (hl : l ≤ a) (ha : a ≤ r) (w p : Bool) (ds : List ℕ) :
    mergeStack (farData N s m l a w p ds) (stack N s w p (ds ++ [m]) (newFar N s m l a r)) =
      farData N s m l r w p ds := by
  have hd : Disjoint (outside N s m l a) (newFar N s m l a r) := by
    refine disjoint_left.mpr fun i h1 h2 => ?_
    exact (not_lt.mpr (mem_Ioc.mp (mem_sdiff.mp h1).1).2) (mem_Ioc.mp (mem_sdiff.mp h2).1).1
  rw [farData,farData,mergeSpec _ _ _ _ _ hd,← outsideSplit hl ha]

end Rectangles.Analysis.Line
