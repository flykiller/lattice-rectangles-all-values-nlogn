import FastIndexPath
import SampleAddress
import SampleFlat
import SampleShelf
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Finset
open scoped Classical
variable {S : Finset ℕ} {l r : ℕ} {g : ℕ → ℕ} {C : ChartZ} {N : ℕ} {u : ℝ}

theorem windowSpec (h : ∀ i, i ∈ S ↔ ∃ k, l ≤ k ∧ k < r ∧ g k = i)
    (hs : ∀ i j, l ≤ i → i < j → j < r → g i < g j) :
    captures S 0 (window l r g) := by
  have he (k : ℕ) (hl : l ≤ k) (hr : k < r) := (h (g k)).mpr ⟨k,hl,hr,rfl⟩
  have hm (i j : ℕ) (hi : l ≤ i) (hij : i ≤ j) (hj : j < r) : g i ≤ g j := by
    rcases hij.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact (hs i j hi hlt hj).le
  unfold window
  split
  · change S = ∅
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩; rw [h] at hi; revert hi
    rintro ⟨k,hk,hk',_⟩; omega
  split
  · simp only [captures,zero_add]
    ext i
    rw [h,mem_singleton]
    constructor
    · rintro ⟨k,hk,hk',rfl⟩; rw [show k = l by omega]
    · rintro rfl; exact ⟨l,le_rfl,by omega,rfl⟩
  simp only [captures,zero_add]
  refine ⟨he _ le_rfl (by omega),he _ (by omega) (by omega),he _ (by omega) (by omega),
    hs _ _ le_rfl (by omega) (by omega),?_,?_⟩
  · intro i hi
    obtain ⟨k,hk,hk',rfl⟩ := (h i).mp hi
    exact ⟨hm _ _ le_rfl hk hk',hm _ _ hk (by omega) (by omega)⟩
  · intro i hi
    obtain ⟨k,hk,hk',rfl⟩ := (h i).mp hi
    intro ht
    have : l ≠ k := fun he => (ne_of_lt ht) (congrArg g he)
    exact hm _ _ (by omega) (by omega) hk'

def readTips (f : ℕ → ℂ) (a : Row → ℂ) (t : ℝ) : Tips → ℂ
  | .empty => 0
  | .one i => f i
  | .many i j k => a (extract t i j k)

theorem readTipsEq {v : Tips} (h : captures S 0 v) (f : ℕ → ℂ) (a : Row → ℂ) (t : ℝ) :
    readTips f a t v =
    match tryRow t S with
    | [] => if hn : S.Nonempty then f (S.min' hn) else 0
    | row::_ => a row := by
  cases v with
  | empty => simp [show S = ∅ from h,readTips,tryRow]
  | one b =>
    simp only [captures,zero_add] at h
    simp [h,readTips,tryRow]
  | many b c d =>
    simp only [captures,zero_add] at h
    rw [detectAny h]; rfl

def reservedList (A B : ℕ) (c : OrderCode) (F : FrameZ) :=
  (permZ A B c).filter fun i => decide (¬ F.keep i)

def boxTips (C : ChartZ) (F : FrameZ) :=
  let s := C.s
  let T := (reservedList s.A s.B (orderCode s.A s.B s.a s.b) F).toArray
  let rank := fun e => binaryRank (fun i => projZ s.a s.b i ≤ e) T
  window (rank s.l) (rank s.r) (fun k => idx C (T.getD k (0,0)))

theorem boxSpec (hc : Fits N u C) (F : FrameZ) :
    captures ((skipped C.s F).image (idx C)) 0 (boxTips C F) := by
  let s := C.s
  let c := orderCode s.A s.B s.a s.b
  let L := reservedList s.A s.B c F
  let f := projZ s.a s.b
  let rank := fun e => binaryRank (fun i => f i ≤ e) L.toArray
  let get := fun k => L.toArray.getD k (0,0)
  have ho : L.Pairwise (fun i j => f i ≤ f j) :=
    List.Pairwise.filter _ (projectionSorted _ _ _ _)
  have hf (e : ℤ) : isFront (fun i => f i ≤ e) L :=
    ho.imp (by intro i j h; exact fun h' => h.trans h')
  have hb (e : ℤ) : rank e ≤ L.length := by
    unfold rank; rw [binaryExact (hf e)]; exact frontBounds .. 
  have hg (i : ℕ) (hi : i < L.length) : get i = L[i] := by
    simp [get,Array.getD_eq_getD_getElem?,hi]
  have hi (e : ℤ) (i : ℕ) (h : i < L.length) : f (get i) ≤ e ↔ i < rank e := by
    unfold rank; rw [hg i h,binaryExact (hf e)]; exact frontIndex (hf e) _ _
  obtain ⟨he,hd,_⟩ := sortedProperties (gridBox s.A s.B) (surrogate s.B c)
  have hnd : L.Nodup := List.Nodup.filter _ hd
  have mem (p : VecZ) : p ∈ L ↔ p ∈ gridBox s.A s.B ∧ ¬ F.keep p := by
    rw [← he,List.mem_toFinset]
    simp only [L,reservedList,List.mem_filter,decide_eq_true_eq,permZ]
  have hm (p : VecZ) : p ∈ skipped C.s F ↔ p ∈ L ∧ s.l < f p ∧ f p ≤ s.r := by
    rw [mem,skipped,areaZ,mem_filter,regionZ,mem_filter]
    unfold f s; tauto
  have hh (i : ℕ) (h : i < L.length) :
      get i ∈ skipped C.s F ↔ rank s.l ≤ i ∧ i < rank s.r := by
    have hj : get i ∈ L := by rw [hg i h]; exact List.getElem_mem _
    rw [hm,and_iff_right hj,← not_le,hi _ _ h,hi _ _ h,not_lt]
  apply windowSpec (l:=rank s.l) (r:=rank s.r) (g:=fun k => idx C (get k))
  · intro i
    rw [mem_image]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ((hm _).mp hp).1
      rw [← hg _ hk] at hp
      exact ⟨k,((hh k hk).mp hp).1,((hh k hk).mp hp).2,by rw [hg k hk]⟩
    · rintro ⟨k,hk,hr,rfl⟩
      exact ⟨_,(hh k (hr.trans_le (hb _))).mpr ⟨hk,hr⟩,rfl⟩
  · intro i j hl hij hr
    have hj := hr.trans_le (hb s.r)
    have hix := hij.trans hj
    have hx := (mem_filter.mp ((hh i hix).mpr ⟨hl,hij.trans hr⟩)).1
    have hy := (mem_filter.mp ((hh j hj).mpr ⟨hl.trans hij.le,hr⟩)).1
    have hz : f (get i) ≤ f (get j) := by
      rw [hg i hix,hg j hj]; exact List.pairwise_iff_getElem.mp ho _ _ _ _ hij
    apply lt_of_le_of_ne
    · exact Int.toNat_le_toNat (add_le_add_right hz _)
    · intro heq
      have he' := hc.distinct hx hy heq
      rw [hg i hix,hg j hj] at he'
      exact hij.ne (hnd.getElem_inj_iff.mp he')
end Rectangles.Analysis.Line.Nodal
