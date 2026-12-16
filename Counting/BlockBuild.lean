import BlockTest
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d : ℕ}

def updateRow (N d : ℕ) (left : ℕ → ℕ) (w p : Bool) (ds : List ℕ)
    (i : ℕ) (prev : Array Stack) :=
  let m := localScale N d
  let a := i*d
  let r := (i+1)*d
  let l := left r
  Array.ofFn fun j : Fin (bins N m) =>
    let s := representative N m j.val
    if l = r then stack N s w p (ds ++ [m]) ∅ else
      let F := (Ioc a r).filter (fun x => ¬testNear N s m l x)
      mergeStack (prev.getD j.val []) (stack N s w p (ds ++ [m]) F)

def sweepRows (N d : ℕ) (left : ℕ → ℕ) (w p : Bool) (ds : List ℕ) :=
  let init := rowAt N d left w p ds 0
  let T := scan init (updateRow N d left w p ds) (N.sqrt/d)
  Array.ofFn fun i : Fin (N.sqrt/d) => T.getD (i.val+1) init

theorem sweepRowsEq (hn : 2^32 ≤ N) (hd : d ≤ 2*N.sqrt) {left : ℕ → ℕ} (h : alignedLeft d left)
    (w p : Bool) (ds : List ℕ) : sweepRows N d left w p ds = buildRows N d left w p ds := by
  have hm : 0 < localScale N d :=
    lt_of_lt_of_le (by unfold baseScale rad; positivity : 0 < baseScale N) (le_max_left _ _)
  have hk : localScale N d ≤ 2*N.sqrt := max_le (scaleFacts hn).1 hd
  have ht := suitableFrom (readyFrom hn) (le_max_left (baseScale N) d)
  have he : updateRow N d left w p ds = stepRow N d left w p ds := by
    funext j t
    unfold updateRow stepRow
    dsimp only
    apply congrArg Array.ofFn
    funext k
    split
    · rfl
    · rename_i hh
      obtain ⟨hl,ha⟩ := (h j).resolve_left hh
      rw [testNew hm hk ht (hl.le.trans ha)]
  rw [← scanRowsEq h,sweepRows,he]
  rfl

def sweepBanks (N : ℕ) (w p : Bool) : Banks :=
  let L := balanced N
  ⟨sweepRows N L.top (fun _ => 0) w p [L.leaf,L.mid,L.top],
   sweepRows N L.mid (fun b => b/L.top*L.top) w p [L.leaf,L.mid],
   sweepRows N L.leaf (fun b => b/L.mid*L.mid) w p [L.leaf]⟩

theorem sweepBanksEq (hn : 2^32 ≤ N) (w p : Bool) : sweepBanks N w p = buildBanks N w p := by
  let L := balanced N
  have ht := lengths (by omega : 2 ≤ N)
  have hm := (Nat.le_of_dvd L.topPos L.divides').trans ht
  have hl := (Nat.le_of_dvd L.midPos L.divides).trans hm
  have hz : alignedLeft L.top (fun _ => 0) := fun _ => Or.inr ⟨rfl,Nat.zero_le _⟩
  unfold sweepBanks buildBanks
  dsimp only
  rw [sweepRowsEq hn ht hz,sweepRowsEq hn hm (parentLeft L.midPos L.topPos L.divides'),
    sweepRowsEq hn hl (parentLeft L.pos L.midPos L.divides)]

def sweepAll (N : ℕ) : Prepared :=
  ⟨both (fun w => both (sweepBanks N w)),both (fillCache N)⟩

theorem sweepAllEq (hn : 2^32 ≤ N) : sweepAll N = prepareAll N := by
  simp only [sweepAll,prepareAll,both,sweepBanksEq hn]

open Geometry
def sweepCount (N n : ℕ) :=
  if 2^32 ≤ N then
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (cacheInput (sweepAll N) N)) n
  else routedCount N n

theorem sweepCountCorrect (hn : n ≤ N) :
    sweepCount N n = ((rectangles n).card : ℤ) := by
  rw [← cacheCountCorrect hn,sweepCount,cacheCount]
  split
  · rw [sweepAllEq (by assumption)]
  · rfl

end Rectangles.Analysis.Line
