import FastTableCore
import LeafCache
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s m l r : ℕ}
structure Prepared where
  blocks : (Banks × Banks) × (Banks × Banks)
  tails : Cabinet × Cabinet

def chooseBit {A : Type} (t : A × A) (b : Bool) := if b then t.2 else t.1

theorem bitExact {A : Type} (f : Bool → A) (b : Bool) : chooseBit (both f) b = f b := by
  cases b <;> rfl

def prepareAll (N : ℕ) : Prepared :=
  ⟨both (fun w => both (buildBanks N w)),both (fillCache N)⟩

def cacheStore (T : Prepared) (N s : ℕ) (w p : Bool) : Tables :=
  { useBanks N s w p (chooseBit (chooseBit T.blocks w) p) with tail := cacheTail N s w p (chooseBit T.tails w) }

theorem cachePrefix (hn : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) {e : ℕ} (he : e ≤ N.sqrt) :
    Tree.read (balanced N) (cacheStore (prepareAll N) N s w p) e =
    Tree.read (balanced N) (referenceStore N s w p) e := by
  rw [← leafPrefix hn hs w p he]
  simp only [Tree.read,cacheStore,prepareAll,bitExact,cacheTailEq hn he,leafStore,localStore]
def cachePair (T : Prepared) (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (cacheStore T N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (cacheStore T N s f p) (max 1 (j-K)) ((j-1)/2))

def cacheLayer (T : Prepared) (N s : ℕ) (w : Bool) := ∑ j ∈ Safe.keys N s, cachePair T N s w j

def cacheInput (T : Prepared) (N : ℕ) (s : ℕ) := pack (cacheLayer T N s false) (cacheLayer T N s true)

theorem cacheInterval (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) (l : ℕ) (hr : r ≤ N.sqrt) :
    interval (balanced N) (cacheStore (prepareAll N) N s w p) l r =
    interval (balanced N) (referenceStore N s w p) l r := by
  unfold interval
  split
  · rw [cachePrefix hN hs w p hr,cachePrefix hN hs w p (show l-1 ≤ N.sqrt by omega)]
  · rfl

theorem cacheLayerEq (hN : 2^32 ≤ N) (hs : s < grid N) (w : Bool) :
    cacheLayer (prepareAll N) N s w = referenceLayer N s w := by
  unfold cacheLayer referenceLayer
  refine sum_congr rfl ?_
  intro j hj
  have hj' : j < 2*N.sqrt := (mem_Ico.mp (mem_filter.mp hj).1).2
  unfold cachePair referencePair
  dsimp only
  refine congrArg₂ (pair N.sqrt j (dVal N (safePoint N s) j) (dDot N (safePoint N s) j) w) ?_ ?_
  · funext f p
    split
    · exact cacheInterval hN hs f p _ (by omega)
    · rfl
  · funext f p
    exact cacheInterval hN hs f p _ (by omega)

def cacheCount (N n : ℕ) :=
  if 2^32 ≤ N then
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (cacheInput (prepareAll N) N)) n
  else routedCount N n

theorem cacheCountCorrect {n : ℕ} (hn : n ≤ N) :
    cacheCount N n = ((rectangles n).card : ℤ) := by
  unfold cacheCount
  split
  · rename_i h
    have hN : 2^32 ≤ N := h
    refine fastCertificate (by omega : 2 ≤ N) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) ?_ hn
    intro s hs
    have he : cacheInput (prepareAll N) N s = referenceInput N s := by
      rw [cacheInput,referenceInput,cacheLayerEq hN hs,cacheLayerEq hN hs]
    rw [he]
    exact referenceInputBound hN s
  · exact routedCountCorrect hn

def cacheEntries (N : ℕ) :=
  ∑ w : Bool, (leafSpace N w + ∑ p : Bool, bankSlots (buildBanks N w p))

theorem cacheLinear (hn : 2^32 ≤ N) :
    cacheEntries N ≤ (2*(keyConstant*8931*3*2048)+4*139776)*N := by
  unfold cacheEntries
  have hh (w : Bool) : leafSpace N w + (∑ p : Bool, bankSlots (buildBanks N w p)) ≤
      keyConstant*8931*3*2048*N + 2*(139776*N) := by
    refine Nat.add_le_add (leafLinear (by omega) w) ?_
    simpa using sum_le_sum (s := (univ : Finset Bool)) (fun p _ => bankSharp hn w p)
  refine (sum_le_sum (s := (univ : Finset Bool)) (fun w _ => hh w)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
  ring

theorem cacheResult {n : ℕ} (h : 2^32 ≤ N) (hn : n ≤ N) :
    cacheCount N n = ((rectangles n).card : ℤ) ∧
    cacheEntries N ≤ (2*(keyConstant*8931*3*2048)+4*139776)*N ∧
    ∀ w, leafWork N ≤ leafSpace N w :=
  ⟨cacheCountCorrect hn,cacheLinear h,leafWorkSpace N⟩

end Rectangles.Analysis.Line
