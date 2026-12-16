import FastPacked
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Poles Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Row where
  head : Code
  values : Array Code

def empty : Row := ⟨num 0,#[]⟩
def atKey (t : Row) (k : ℕ) := t.values.getD k (num 0)
def magnitude (N : ℕ) := Memo.floorBits N + 100*(precision N+5)

def part (t : Memo.Bank) (N d : ℕ) (ord w : Bool) (f : Bool → Bool → ℕ → ℕ → ℕ → Code) (p : Pair) :=
  mul (mul (Memo.window N t p.1) (if w then num (p.1-p.2) else num 1))
    (f ord w d p.1 (p.1+p.2))

def row (t : Memo.Bank) (N d : ℕ) (ord w : Bool) :=
  let l := Sparse.support N.sqrt d
  let a := gather d l (part t N d ord w constantPart) (part t N d ord w variablePart)
  let n := l.length
  let H := magnitude N
  (⟨Cached.save H (fixed n a),Array.ofFn fun k : Fin d =>
      Cached.save H (cell n a k.val)⟩ : Row)

def shelf (t : Memo.Bank) (N : ℕ) (ord w : Bool) :=
  Array.ofFn fun d : Fin (4*N.sqrt) =>
    if d.val = 0 then empty else row t N d.val ord w

noncomputable section
open scoped Classical
variable {N d : ℕ}

structure GoodRow (N d : ℕ) (ord w : Bool) (a : Row) : Prop where
  head : Good a.head (fixedSum ord N.sqrt (weights N) w d)
  values : ∀ k < d, Good (atKey a k) (Poles.bucket ord N.sqrt (weights N) w d k)

theorem rowGood (hn : 2 ≤ N) (hd : 0 < d) (ord w : Bool) :
    GoodRow N d ord w (row (Memo.build N) N d ord w) := by
  let l := Sparse.support N.sqrt d
  let f := part (Memo.build N) N d ord w constantPart
  let g := part (Memo.build N) N d ord w variablePart
  let a := gather d l f g
  obtain ⟨_,_,hf,hg⟩ := gatherSpec d l f g
  have hc (p : Pair) (hp : p ∈ scanPairs N.sqrt d) :
      Good (f p) (scalar (weights N) N.sqrt w p * fixedTerm ord w d p.1 (p.1+p.2)) ∧
      Good (g p) (scalar (weights N) N.sqrt w p * multiplier ord w d p.1 (p.1+p.2)) := by
    obtain ⟨ha,hj,_,_⟩ := included (mem_filter.mp hp).1
    simp only [f,g,part,Memo.windowEq]
    exact ⟨(scalarGood hn w p).product (constantGood ha hj ord w d),
      (scalarGood hn w p).product (variableGood ha hj ord w d)⟩
  constructor
  · apply Cached.saveGood
    change Good (fixed l.length a) _
    rw [show fixed l.length a = combine l f from hf,fixedSum]
    exact summed (Sparse.nodup _ _) (Sparse.supportEq _ hd) (fun p hp => (hc p hp).1)
  · intro k hk
    have he : atKey (row (Memo.build N) N d ord w) k =
        Cached.save (magnitude N) (cell l.length a k) := by
      simp only [atKey,row,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hk,
        Option.getD_some]
      rfl
    rw [he]
    apply Cached.saveGood
    rw [show cell l.length a k = _ from hg k hk,Poles.bucket,sum_filter]
    apply summed (Sparse.nodup _ _) (Sparse.supportEq _ hd)
    intro p hp
    change Good (if slot d p = k then g p else num 0)
      (if slot d p = k then scalar (weights N) N.sqrt w p * multiplier ord w d p.1 (p.1+p.2) else 0)
    split
    · exact (hc p hp).2
    · simpa using goodNum 0

theorem shelfGood (hn : 2 ≤ N) (hd : d ∈ Ico 1 (4*N.sqrt)) (ord w : Bool) :
    GoodRow N d ord w ((shelf (Memo.build N) N ord w).getD d empty) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  simp only [shelf,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hu,Option.getD_some,
    ite_eq_right (show d ≠ 0 by omega)]
  exact rowGood hn hl ord w

end
end Rectangles.Analysis.Digits.Fast.Machine
