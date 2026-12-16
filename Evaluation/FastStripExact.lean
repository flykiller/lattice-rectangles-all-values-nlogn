import FastStripRows
namespace Rectangles.Analysis.Digits.Fast.Strip
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {N s m l r : ℕ} {D : ℤ}

open Finset
variable {i : ℕ} {p q : VecZ}

theorem chartInj (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (hx : abscissa (tileChart N s m l r) p = abscissa (tileChart N s m l r) q)
    (hy : liftAt (tileChart N s m l r) p = liftAt (tileChart N s m l r) q) : p = q := by
  let o := cornerPair N s m l
  let b := basisZ N m (middle N s m)
  have ep := moveCorner (N:=N) (s:=s) (m:=m) (l:=l) (r:=r) p
  have eq := moveCorner (N:=N) (s:=s) (m:=m) (l:=l) (r:=r) q
  have he : decodeZ b.1 b.2 (o.1+p.1,o.2+p.2) = decodeZ b.1 b.2 (o.1+q.1,o.2+q.2) :=
    Prod.ext (ep.1.symm.trans (hx.trans eq.1)) (ep.2.symm.trans (hy.trans eq.2))
  have hd : crossZ b.1 b.2 = 1 := (basisBound hm hk _).1
  have ht := congrArg (encodeZ b.1 b.2) he
  rw [encodeDecode hd,encodeDecode hd] at ht
  exact Prod.ext (add_left_cancel (congrArg Prod.fst ht)) (add_left_cancel (congrArg Prod.snd ht))

def hit (N s m l r : ℕ) (c : ChartZ) (p : VecZ) (i : ℕ) :=
  selected N s m l r c p && decide (abscissa c p = (i:ℤ))

theorem sound (hm : 0 < m) (hk : m ≤ 2*N.sqrt) {c : ChartZ}
    (h : hit N s m l r c p i = true) : i ∈ rest N s m l r := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,selectedEq hm hk] at h
  obtain ⟨⟨_,hl,hr,he,ht⟩,hi⟩ := h
  rw [hi,Int.cast_natCast] at ht
  rw [hi,Int.cast_natCast,ht] at he
  exact memRest.mpr ⟨mem_Ioc.mpr (by omega),he⟩

theorem once (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*Line.rad N*m)
    (hi : i ∈ rest N s m l r) :
    ∃! p, hit N s m l r (chart N s m l r) p i = true := by
  obtain ⟨p,hp,hx,hy⟩ := Nodal.projected hm hk hlen hi
  obtain ⟨hs,he⟩ := memRest.mp hi
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hs
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,chartEq hm hk,selectedEq hm hk]
  refine ⟨p,?_,?_⟩
  · simp only [hx,hy,Int.cast_natCast]
    exact ⟨⟨hp,by omega,by omega,he,by trivial⟩,by trivial⟩
  · rintro q ⟨⟨_,_,_,_,hy'⟩,hx'⟩
    exact chartInj hm hk (hx'.trans hx.symm) (by rw [hy',hx',Int.cast_natCast,hy]; rfl)

theorem exactStrip (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*Line.rad N*m)
    (s i : ℕ) :
    i ∈ rest N s m l r ↔ ∃! p, hit N s m l r (chart N s m l r) p i = true := by
  refine ⟨once hm hk hlen,?_⟩
  rintro ⟨p,hp,_⟩
  exact sound hm hk hp

end Rectangles.Analysis.Digits.Fast.Strip
