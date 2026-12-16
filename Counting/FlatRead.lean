import SharedAccess
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

theorem detPreserved {u v : VecZ} (h : crossZ u v = 1) (x y z : VecZ) :
    deltaZ (encodeZ u v x) (encodeZ u v y) (encodeZ u v z) = deltaZ x y z := by
  calc
    _ = crossZ u v * deltaZ x y z := by unfold deltaZ encodeZ crossZ; ring
    _ = _ := by rw [h,one_mul]

theorem spanUnique {a d : ℝ} (h : extentZ a d = 0) {i j : ℤ}
    (hi : i ∈ spanZ a d) (hj : j ∈ spanZ a d) : i = j := by
  have hh := padded a d
  unfold widthZ at hh
  rw [spanZ,mem_Icc] at hi hj
  omega

def flatTile (N s m l r : ℕ) :=
  let C := tileChart N s m l r
  C.s.A = 0 ∨ C.s.B = 0

theorem flatDet (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m)
    (hf : flatTile N s m l r) {a c i : ℕ} (ha : a ∈ rest N s m l r)
    (hc : c ∈ rest N s m l r) (hi : i ∈ rest N s m l r) :
    let t := middle N s m
    detZ ((c:ℤ)-a) (tag t c-tag t a) ((i:ℤ)-a) (tag t i-tag t a) = 0 := by
  let k := keyZ N s m
  have h (x) (hx : x ∈ rest N s m l r) := mem_product.mp (groupContains hm hlen hx)
  have he : deltaZ (k a) (k c) (k i) = 0 := by
    rcases hf with h1|h2
    · have eq (x) (hx : x ∈ rest N s m l r) : (k x).1 = (k a).1 :=
        spanUnique h1 (h x hx).1 (h a ha).1
      simp [deltaZ,eq c hc,eq i hi]
    · have eq (x) (hx : x ∈ rest N s m l r) : (k x).2 = (k a).2 :=
        spanUnique h2 (h x hx).2 (h a ha).2
      simp [deltaZ,eq c hc,eq i hi]
  unfold k keyZ at he
  rw [detPreserved (basisBound hm hk _).1] at he
  intro t
  rw [detZ,mul_comm (tag t c - tag t a)]
  exact he

def flatRead (N s m l r : ℕ) (w p : Bool) :=
  let S := rest N s m l r
  match tryRow (middle N s m) S with
  | [] => if h : S.Nonempty then targetRow N s w p (S.min' h) else 0
  | row::_ => arrayRow N s w p row

theorem flatError (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (hlen : r-l ≤ 2*rad N*m) (hf : flatTile N s m l r)
    (hh : (uniformPlan N m).H ≤ 1/(512*growthR N))
    (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N)) (w p : Bool) :
    let S := rest N s m l r
    ‖flatRead N s m l r w p - ∑ i ∈ S, targetRow N s w p i‖ ≤
      S.card*(tolerance N s/N.sqrt) := by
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
    have hg : good N s (extract (middle N s m) a b c) := by
      refine ⟨(by have := (mem_Ioc.mp (memRest.mp h.lo).1).1; change 0 < a; omega),
        Nat.sub_pos_of_lt h.lt,?_,nearPhase hN hr hm hh hu h.lo,?_⟩
      · rw [hi]
        exact (mem_Ioc.mp (memRest.mp h.hi).1).2.trans hr
      · rw [affine,hi,ht]
        exact nearPhase hN hr hm hh hu h.hi
    have he := rowBound hN w p hg
    rw [hsup,← arrayRowEq hN hg w p] at he
    unfold flatRead
    dsimp only
    rw [detectAny (t:=middle N s m) h]
    exact he
  · have hs : S.card ≤ 1 := by omega
    have he : flatRead N s m l r w p = ∑ i ∈ S, targetRow N s w p i := by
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
    have := tolPos N s
    positivity
end Rectangles.Analysis.Line
