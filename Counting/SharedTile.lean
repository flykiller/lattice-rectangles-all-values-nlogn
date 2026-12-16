import SharedResult
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

def cornerZ (a d : ℝ) : ℤ := ⌈a-d⌉
def widthZ (a d : ℝ) := (⌊a+d⌋-⌈a-d⌉).toNat
def extentZ (a d : ℝ) := if widthZ a d = 0 then 0 else 2^Nat.clog 2 (widthZ a d)

theorem padded (a d : ℝ) : widthZ a d ≤ extentZ a d := by
  unfold extentZ
  split
  · omega
  · exact Nat.le_pow_clog (by decide) _

theorem dyadicExtent {a d : ℝ} (h : 0 < extentZ a d) :
    0 < widthZ a d ∧ extentZ a d = 2^Nat.clog 2 (widthZ a d) ∧
    extentZ a d + 1 ≤ 2*widthZ a d := by
  have hw : widthZ a d ≠ 0 := by intro he; simp [extentZ,he] at h
  rw [extentZ,ite_eq_right hw]
  refine ⟨by omega,rfl,?_⟩
  by_cases he : widthZ a d = 1
  · simp [he]
  have hw' : 1 < widthZ a d := by omega
  have hp := Nat.clog_pos (by decide : 1 < 2) hw'
  have hl := Nat.pow_pred_clog_lt_self 2 hw'
  rw [Nat.pred_eq_sub_one] at hl
  rw [← Nat.sub_add_cancel hp,pow_succ]
  change 2^(Nat.clog 2 (widthZ a d) - 1)*2+1 ≤ 2*widthZ a d
  omega

theorem spanExtent {a d : ℝ} (h : 0 < extentZ a d) :
    ((extentZ a d:ℝ)+1) ≤ 4*d := by
  have ha := (dyadicExtent h).1
  have hb := (dyadicExtent h).2.2
  have he : (widthZ a d:ℝ) = (⌊a+d⌋:ℝ)-⌈a-d⌉ := by
    exact_mod_cast (show (widthZ a d:ℤ) = ⌊a+d⌋-⌈a-d⌉ by unfold widthZ at *; omega)
  have hc : (extentZ a d:ℝ)+1 ≤ 2*widthZ a d := by exact_mod_cast hb
  linarith [Int.floor_le (a+d),Int.le_ceil (a-d)]

def tileChart (N s m l r : ℕ) : ChartZ :=
  let t := middle N s m
  let C := factorZ m
  let W := windowZ N m
  let b := basisZ N m t
  let i := centerZ t l b.2
  let j := -centerZ t l b.1
  let d := reachZ C t W b.2
  let e := reachZ C t W b.1
  let o := decodeZ b.1 b.2 (cornerZ i d,cornerZ j e)
  ⟨⟨extentZ i d,extentZ j e,b.1.1,b.2.1,(l:ℤ)-o.1,(max l r:ℕ)-o.1,
     sub_le_sub_right (by exact_mod_cast le_max_left l r) _⟩,o,b.1.2,b.2.2⟩

def cornerPair (N s m l : ℕ) : VecZ :=
  let t := middle N s m
  let b := basisZ N m t
  (cornerZ (centerZ t l b.2) (reachZ (factorZ m) t (windowZ N m) b.2),
   cornerZ (-centerZ t l b.1) (reachZ (factorZ m) t (windowZ N m) b.1))

theorem moveCorner (p : VecZ) :
    let C := tileChart N s m l r
    let o := cornerPair N s m l
    abscissa C p = (readZ N s m (o.1+p.1,o.2+p.2)).1 ∧
    liftAt C p = (readZ N s m (o.1+p.1,o.2+p.2)).2 := by
  let b := basisZ N m (middle N s m)
  let o := cornerPair N s m l
  change (decodeZ b.1 b.2 o).1+projZ b.1.1 b.2.1 p =
      (decodeZ b.1 b.2 (o.1+p.1,o.2+p.2)).1 ∧
    (decodeZ b.1 b.2 o).2+projZ b.1.2 b.2.2 p =
      (decodeZ b.1 b.2 (o.1+p.1,o.2+p.2)).2
  simp only [decodeZ,projZ]
  constructor <;> ring

theorem clipIff (p : VecZ) :
    let C := tileChart N s m l r
    p ∈ areaZ C.s ↔ p ∈ gridBox C.s.A C.s.B ∧ (l:ℤ) < abscissa C p ∧ abscissa C p ≤ (r:ℤ) := by
  intro C
  have he : C.s.l = (l:ℤ)-C.o.1 := rfl
  have hf : C.s.r = ((max l r:ℕ):ℤ)-C.o.1 := rfl
  simp only [areaZ,regionZ,mem_filter,he,hf,abscissa]
  simp only [sub_lt_iff_lt_add,le_sub_iff_add_le,add_comm _ C.o.1]
  rw [Nat.cast_max,le_max_iff]
  constructor
  · rintro ⟨hg,hl,hr⟩; exact ⟨hg,hl,hr.resolve_left (not_le.mpr hl)⟩
  · rintro ⟨hg,hl,hr⟩; exact ⟨hg,hl,Or.inr hr⟩

theorem withinTile : chartSet (tileChart N s m l r) ⊆ Ioc l r := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  have hh := (clipIff p).mp hp
  rw [mem_Ioc,idx]
  omega

theorem moveAxis {a d : ℝ} {x : ℤ} (h : x ∈ spanZ a d) :
    x-cornerZ a d ∈ Icc (0:ℤ) (extentZ a d) := by
  rw [spanZ,mem_Icc] at h
  have hh := padded a d
  unfold widthZ at hh
  rw [mem_Icc,cornerZ]
  omega

theorem tileCovers (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m) (s : ℕ) :
    rest N s m l r ⊆ chartSet (tileChart N s m l r) := by
  intro i hi
  let C := tileChart N s m l r
  let o := cornerPair N s m l
  let k := keyZ N s m i
  let p : VecZ := (k.1-o.1,k.2-o.2)
  have he : (o.1+p.1,o.2+p.2) = k := by simp [p]
  have ha : abscissa C p = i := by
    have hh := (moveCorner (N:=N) (s:=s) (m:=m) (l:=l) (r:=r) p).1
    change abscissa C p = (readZ N s m (o.1+p.1,o.2+p.2)).1 at hh
    rw [hh,he]
    exact congrArg Prod.fst (show readZ N s m k = pointZ N s m i from
      decodeEncode (basisBound hm hk _).1 _)
  have ht := mem_product.mp (groupContains hm hlen hi)
  have hg : p ∈ gridBox C.s.A C.s.B := mem_product.mpr ⟨moveAxis ht.1,moveAxis ht.2⟩
  have hv := mem_Ioc.mp (memRest.mp hi).1
  refine mem_image.mpr ⟨p,(clipIff p).mpr ⟨hg,?_,?_⟩,?_⟩
  · exact lt_of_lt_of_eq (by exact_mod_cast hv.1 : (l:ℤ) < i) ha.symm
  · exact ha.le.trans (by exact_mod_cast hv.2)
  · change (abscissa C p).toNat = i
    rw [ha,Int.toNat_natCast]
end Rectangles.Analysis.Line
