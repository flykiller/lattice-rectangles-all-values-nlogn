import FastLeafCoordinates
namespace Rectangles.Analysis.Digits.Fast.Short
open Line Line.Fixed Safe Far
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
variable {N l n m d j : ℕ}

theorem fetchZEq (hN : 2^32 ≤ N) (hl : l ≤ N.sqrt) (x : ℤ) (hm : 0 < m) (w : Bool) :
    fetchZ N (integerAll N w) x m l = integerLeaf N w (key N x m l) := by
  have he : fetchZ N (integerAll N w) x m l = fetch N (integerAll N w) (key N x m l) := rfl
  rw [he,integerAllEq,keyEq N x hm,fetchEq hN hl]
  simp only [integerLeaf,putLeaf,integerColumnEq]

noncomputable def decode (N l : ℕ) (p : Bool) (z : VecZ × VecZ) :=
  wt N p l * unpack (keepBits N) z.1 +
  (if p then 1/(N.sqrt:ℂ) else 0)*unpack (keepBits N) z.2

theorem decodeReadZ (N : ℕ) (T : Cache) (x : ℤ) (m l n d j : ℕ) (p : Bool) :
    decode N l p (readZ N T x m l n d j) =
    loadPair N n p l (fetchPair (fetchZ N T x m l) d j) := by
  simp only [decode,readZ,loadPair,fetchPair]

theorem readZError (hN : 2^32 ≤ N) (hn : n ≤ width N) (hl : l ≤ N.sqrt)
    (x : ℤ) (hm : 0 < m) (w p : Bool) (hd : d < Nodal.orders) (hj : j < d+1) :
    ‖decode N l p (readZ N (integerAll N w) x m l n d j) -
       reference N n w p l (Nodal.leafKey N ((x:ℝ)/m) l) d j‖ ≤
      2*leafM N*stepSize (leafBits N) := by
  have hw : width N = leafM N := rfl
  rw [hw] at hn
  have he : fetchZ N (integerAll N w) x m l = putLeaf N w (Nodal.leafKey N ((x:ℝ)/m) l) := by
    simp only [fetchZEq hN hl x hm,keyEq N x hm,integerLeaf,integerColumnEq,putLeaf]
  simpa only [decodeReadZ,he] using
    pairError hN hn hl w p (Nodal.leafKey N ((x:ℝ)/m) l) hd hj

open Finset
-- Only the analysis uses complex blending. The integer reader returns
-- the two raw columns, with no phase approximation hidden in the lookup.
noncomputable def farZ (N : ℕ) (T : Cache) (x : ℤ) (m l n : ℕ) (p : Bool) :=
  let u := displace N (Nodal.leafA N ((x:ℝ)/m) l)
  let v := displace N (Nodal.leafB N ((x:ℝ)/m))
  ∑ d ∈ range Nodal.orders, ∑ j ∈ range (d+1),
    blend u v d j * decode N l p (readZ N T x m l n d j)

theorem farZError (hN : 2^32 ≤ N) (hn : n ≤ width N) (hl : l ≤ N.sqrt)
    (x : ℤ) (hm : 0 < m) (w p : Bool) :
    ‖farZ N (integerAll N w) x m l n p - Nodal.leafSum N ((x:ℝ)/m) l n w p‖ ≤
      stepSize (nodeBits N+2) := by
  have hw : width N = leafM N := rfl
  rw [hw] at hn
  have he : fetchZ N (integerAll N w) x m l = putLeaf N w (Nodal.leafKey N ((x:ℝ)/m) l) := by
    simp only [fetchZEq hN hl x hm,keyEq N x hm,integerLeaf,integerColumnEq,putLeaf]
  simpa only [farZ,decodeReadZ,he,farValue] using farError hN hn hl ((x:ℝ)/m) w p

end Rectangles.Analysis.Digits.Fast.Short
