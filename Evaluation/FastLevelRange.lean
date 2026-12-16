import FastLevelPrefix
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

open _root_.Rectangles.Analysis.Tree
variable {e : ℕ} {R : ReadZ}

noncomputable def model (N b : ℕ) (R : ReadZ) (w p : Bool) :=
  make N (Box.model N) (build line b (coeffBits N+2) N w p R) (integerAll N w)

theorem lastEq (N s e : ℕ) (w p : Bool) (T : Cache) :
    lastValue N s e w p (leaf N s (floorBlock (width N 2) e) T).data =
      tailRead N s w p T e := by
  rw [leafEq]
  rfl

theorem prefixEq (hn : 2^32 ≤ N) (hs : s < grid N) (he : e ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    sumParts N s (coeffBits N+2) e w p (readPrefix N s (model N b R w p) e).data =
      Tree.read (balanced N) (Fixed.stagedStore (Fixed.prepare (reader b R) N) N s w p) e := by
  let L := balanced N
  let t := build line b (coeffBits N+2) N w p R
  let k := coeffBits N+2
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hd (d : ℕ) : d ∣ start d e := dvd_mul_left _ _
  have hu := accessEq hn hs L.topPos le_rfl ((startLe L.top e).trans he) (hd _)
    (spanRoot N) k t.high w p
  have hv := accessEq hn hs L.midPos h2 ((startLe L.mid e).trans he) (hd _)
    (spanChild L.topPos (Line.levels N).2.1) k t.mid w p
  have hx := accessEq hn hs L.pos (h1.trans h2) ((startLe L.leaf e).trans he) (hd _)
    (spanChild L.midPos (Line.levels N).2.2.1) k t.low w p
  have hb : unpackLayers k t = nodeBanks (reader b R) N w p := buildEq b N w p R
  have a : width N 4 = L.top := rfl
  have c : width N 3 = L.mid := rfl
  have f : width N 2 = L.leaf := rfl
  have g : floorBlock = start := rfl
  rw [readPrefix,Tree.read]
  split
  · rfl
  · simp only [model,make,precompute,sumParts,integerAllEq,Fixed.stagedStore,
      Fixed.prepare,bitExact,← hb,unpackLayers,a,c,f,g]
    rw [hu,hv,hx]
    exact congrArg (_ + ·) (lastEq N s e w p (putAll N w))

noncomputable def answer (N s k l r : ℕ) (w p : Bool) (a : PreparedZ) :=
  let v := (query N s a l r).data
  sumParts N s k r w p v.1 - sumParts N s k (l-1) w p v.2

theorem intervalError (hn : 2^32 ≤ N) (hs : s < grid N) (hR : Line.precise N (reader b R))
    (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) :
    ‖answer N s (coeffBits N+2) l r w p (model N b R w p) -
      sums (balanced N) (Far.targetRow N s w p) l r‖ ≤ 8*wideTol N s := by
  have hh := Fixed.nodeRange hR hn hs w p l r hr
  rw [answer,query]
  unfold Tree.interval at hh
  split
  · next h =>
    dsimp only
    rw [prefixEq hn hs hr,prefixEq hn hs (show l-1 ≤ N.sqrt by omega)]
    rwa [ite_eq_left h] at hh
  · next h =>
    rw [ite_eq_right h] at hh
    simpa only [sumParts,sub_zero] using hh

end Rectangles.Analysis.Digits.Fast.Level
