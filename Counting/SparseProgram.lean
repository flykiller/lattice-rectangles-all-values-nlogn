import SparseIndices

namespace Rectangles.Analysis.Digits.Sparse
open Line Line.Fixed Line.ZTransform Spread Spread.TwoPass Poles Finset
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

-- Preserve the original precision schedule even for a shorter sum.
def reduced (m : ℕ) (l : List Pair) (f : Pair → Code) : Code :=
  ⟨(l.map fun i => (f i).bound).sum, fun B =>
    let g := extra m
    ZTransform.shrink (2^g) ((l.map fun i => (f i).eval (B+g)).sum)⟩

def term (N : ℕ) (ord w : Bool) (d v : ℕ) (p : Pair) :=
  mul (scalarCode N w p)
    (if ord then second w p.1 (p.1+p.2) d v else first w p.1 (p.1+p.2) d v)

def make (N m : ℕ) (a : List Pair) (ord : Bool) (s : Source) : Packet :=
  let v := (s.2 : ZMod s.1).val
  let H := MainFFT.bits N + (12*TwoPass.widthZ N+5*precision N+26)
  let c := fun w => reduced m a (term N ord w s.1 v)
  let z := mul (packed (c false) (c true)) (Digits.phase s.1 (v*((s.1-1)*((N+1)/2))))
  ⟨↑(MainFFT.len N*v),s.1,z.eval H⟩

def row (N m : ℕ) (ord : Bool) (d : ℕ) :=
  let a := support N.sqrt d
  (unitList d).map (fun u => make N m a ord ⟨d,u⟩)

def input (N : ℕ) : Input :=
  let m := (pairs (2*N.sqrt-1)).length
  let ds := (List.range (4*N.sqrt)).filter (fun d => 1 ≤ d)
  ⟨ds.flatMap (row N m false),ds.flatMap (row N m true),Digits.samples N⟩

def run (N : ℕ) : Array ℤ :=
  if 2 ≤ N then (TwoPass.execute N (input N)).counts.data else Array.replicate N 0

noncomputable section
variable {K d N : ℕ}

theorem zeroTerm (N : ℕ) (ord w : Bool) (d v : ℕ) (p : Pair)
    (h : ¬ (d ∣ p.1 ∨ d ∣ p.1+p.2)) :
    term N ord w d v p = num 0 := by
  rw [not_or] at h
  have hh (a : Code) : mul a (num 0) = num 0 := by
    have hz (k : ℕ) : nearest 0 (2^k) = 0 := by
      simp only [nearest,mul_zero,zero_add]
      exact Int.ediv_eq_zero_of_lt (by positivity) (by
        have hp : (0:ℤ) < 2^k := by positivity
        omega)
    simp [mul,num,times,ZTransform.shrink,hz]
  simp [term,Digits.first,Digits.second,h.1,h.2,hh]

theorem sameSum {α : Type} [AddCommMonoid α] (hd : 0 < d) (N : ℕ) (ord w : Bool)
    (v : ℕ) (f : Code → α) (hf : f (num 0) = 0) :
    ((support N.sqrt d).map (fun p => f (term N ord w d v p))).sum =
    ((pairs (2*N.sqrt-1)).map (fun p => f (term N ord w d v p))).sum := by
  rw [← List.sum_toFinset _ (nodup _ _),← List.sum_toFinset _ (uniquePairs _),supportEq _ hd]
  apply sum_filter_of_ne
  intro p _ he
  by_contra h
  exact he ((congrArg f (zeroTerm _ _ _ _ _ _ h)).trans hf)

theorem sameCol (hd : 0 < d) (N : ℕ) (ord w : Bool) (v : ℕ) :
    reduced (pairs (2*N.sqrt-1)).length (support N.sqrt d) (term N ord w d v) =
    col N ord w d v := by
  change _ = combine (pairs (2*N.sqrt-1)) (term N ord w d v)
  unfold reduced combine
  congr 1
  · exact sameSum hd N ord w v Code.bound rfl
  · funext B
    dsimp only
    congr 1
    exact sameSum hd N ord w v (fun a => a.eval _) (by simp [num])

theorem samePacket (N : ℕ) (ord : Bool) (s : Source) (hd : 0 < s.1) :
    make N (pairs (2*N.sqrt-1)).length (support N.sqrt s.1) ord s = computePacket N ord s := by
  simp only [make,computePacket,sameCol hd,Digits.shift]

theorem sameRows (N : ℕ) (ord : Bool) (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d) :
    ds.flatMap (row N (pairs (2*N.sqrt-1)).length ord) =
    (ds.sigma unitList).map (computePacket N ord) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,List.sigma_cons,List.map_append,List.map_map,ih (fun i hi => hd i (by simp [hi]))]
    apply congrArg (· ++ _)
    apply List.map_congr_left
    intro u _
    exact samePacket N ord ⟨d,u⟩ (hd d (by simp))

theorem sameInput (N : ℕ) : input N = computeInput N (Digits.samples N) := by
  have hd : ∀ d ∈ (List.range (4*N.sqrt)).filter (fun d => decide (1 ≤ d)), 0 < d :=
    fun d h => of_decide_eq_true (List.mem_filter.mp h).2
  simp only [input,computeInput,Digits.sources,sameRows N _ _ hd]

theorem agrees (N : ℕ) : run N = Digits.run N := by
  simp only [run,Digits.run,sameInput,TwoPass.execute,parameters]

theorem correct (N : ℕ) :
    (run N).size = N ∧
    ∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) := by
  rw [agrees]
  exact Digits.correct N

end
end Rectangles.Analysis.Digits.Sparse
