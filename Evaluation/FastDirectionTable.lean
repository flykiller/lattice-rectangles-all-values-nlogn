import FastCatalogSpec
namespace Rectangles.Analysis.Digits.Fast.Direction
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}

open Build
variable {d D l r e : ℕ}

def shift (a : ℕ) (u : VecZ) : VecZ := (u.1+1,u.2-a-1)
def slopes (a b : ℕ) :=
  ((Catalogue.points b (2*a+2)).map (shift a)).mergeSort
    (fun p t => Box.leSlope t.1 t.2 p)
def table (a b : ℕ) := (slopes a b).toArray

theorem memSlopes (a b : ℕ) (p : VecZ) : p ∈ slopes a b ↔ p ∈ directions a b := by
  rw [slopes,(List.mergeSort_perm _ _).mem_iff,List.mem_map]
  simp only [(Catalogue.pointsPerm b (2*a+2)).mem_iff,mem_toList,gridBox,mem_product,
    mem_Icc,directions]
  constructor
  · rintro ⟨x,h,rfl⟩
    simp only [shift]
    omega
  · intro h
    refine ⟨(p.1-1,p.2+a+1),by dsimp; omega,?_⟩
    apply Prod.ext <;> simp only [shift] <;> omega

theorem sorted (a b : ℕ) :
    (slopes a b).Pairwise (fun i j => tilt i ≤ tilt j) := by
  have he (p t : VecZ) : Box.leSlope t.1 t.2 p = true ↔ tilt p ≤ tilt t := Box.leSlopeEq _ _ _
  have hh := List.pairwise_mergeSort (le:=fun i j : VecZ => Box.leSlope j.1 j.2 i)
    (by simp only [he]; exact fun _ _ _ => le_trans)
    (by simp only [Bool.or_eq_true,he]; exact fun _ _ => le_total _ _)
    ((Catalogue.points b (2*a+2)).map (shift a))
  simpa only [he] using! hh

theorem lastOn (S : Finset VecZ) (f : VecZ → ℝ) (s : ℝ) {d : VecZ} (hd : d ∈ S)
    (ys : List VecZ) (hm : ∀ p : VecZ, p ∈ ys ↔ p ∈ S)
    (hs : ys.Pairwise (fun i j => f i ≤ f j)) :
    let q := lastGood ys.toArray f s d
    q ∈ S ∧ (∀ p ∈ S, f p ≤ s → f p ≤ f q) ∧ (f q ≤ s ∨ q = d) := by
  classical
  let P := fun p => f p ≤ s
  have hh : isFront P ys := hs.imp (by intro i j h; exact fun h' => h.trans h')
  let n := frontZ P ys
  have hn : n ≤ ys.length := frontBounds _ _
  have hx (p : VecZ) (hp : p ∈ S) (ht : f p ≤ s) :
      ∃ i : ℕ, ∃ hi : i < ys.length, ys[i] = p ∧ i < n := by
    obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem ((hm p).mpr hp)
    exact ⟨i,hi,hi',(frontIndex hh i hi).mp (hi'.symm ▸ (show P p from ht))⟩
  have hk : lastGood ys.toArray f s d = if n = 0 then d else ys.toArray.getD (n-1) d := by
    unfold lastGood
    rw [binaryExact hh]
  dsimp only
  rw [hk]
  split
  · rename_i h
    refine ⟨hd,?_,Or.inr rfl⟩
    intro p hp ht
    obtain ⟨i,_,_,hi⟩ := hx p hp ht
    omega
  · rename_i h
    have hu : n-1 < ys.length := by omega
    rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_eq_getElem hu,Option.getD_some]
    refine ⟨(hm _).mp (List.getElem_mem _),?_,Or.inl ((frontIndex hh (n-1) hu).mpr (by change n-1 < n; omega))⟩
    intro p hp ht
    obtain ⟨i,hi,hp',hi'⟩ := hx p hp ht
    rw [← hp']
    rcases lt_or_eq_of_le (by omega : i ≤ n-1) with hi''|hi''
    · exact List.pairwise_iff_getElem.mp hs i (n-1) hi hu hi''
    · subst i; exact le_rfl


theorem low {u : VecZ} (h : u ∈ directions a b) :
    tilt (1,-(a:ℤ)-1) ≤ tilt u := by
  simp only [directions,mem_product,mem_Icc] at h
  have hp : (0:ℝ) < u.1 := by exact_mod_cast (show 0 < u.1 by omega)
  simp only [tilt,Int.cast_one,div_one,le_div_iff₀ hp]
  have hh := mul_le_mul_of_nonpos_left h.1.1 (show -(a:ℤ)-1 ≤ 0 by omega)
  rw [mul_one] at hh
  exact_mod_cast hh.trans h.2.1

theorem best (a b : ℕ) (s : ℝ) :
    let u := lastGood (table a b) tilt s (1,-(a:ℤ)-1)
    u ∈ directions a b ∧ tilt u = tilt (chooseTilt a b s) := by
  intro u
  obtain ⟨hu,hm,hf⟩ := lastOn _ tilt s (lowTilt a b) _ (memSlopes a b) (sorted a b)
  obtain ⟨hv,hn⟩ := floorTilt a b s
  refine ⟨hu, le_antisymm ?_ ?_⟩
  · rcases hf with h|h
    · exact hn _ hu h
    · exact (congrArg tilt h).le.trans (low hv)
  · rcases tiltUpper a b s with h|h
    · exact hm _ hv h
    · exact (congrArg tilt h).le.trans (low hu)

theorem codeSpec (a b : ℕ) (x y : ℤ) :
    let c := Box.code a x y (table a b)
    c ∈ orderCodes a b ∧ tilt c.1 = tilt (orderCode a b x y).1 ∧ c.2 = (orderCode a b x y).2 := by
  have he := best a b ((y:ℝ)/x)
  simp only [Box.code,Box.rankEq (Box.leSlopeEq x y),orderCode,directionZ,flipped,
    orderCodes,mem_product,mem_univ,and_true]
  split
  · exact ⟨by simp only [directions,mem_product,mem_Icc]; omega,rfl⟩
  · exact he

