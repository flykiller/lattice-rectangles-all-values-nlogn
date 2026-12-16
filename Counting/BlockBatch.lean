import BlockJobs
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d D m a r : ℕ}

def batchPart (N d t m l a r : ℕ) (w p : Bool) (C : Child) :=
  let f := runJob N t m w p
  let src := ∑ j ∈ range (jobCount N d C), f (jobAt N a r C j)
  let dst := f (.focused m l r) - f (.focused m l a)
  inheritedAt N t r C ++ [(m,storedPoly N (Lagrange.interpolate univ Wide.fixed (src-dst)))]

theorem batchPartEq (hd : leafM N ∣ d) (he : a+d = r) (t m l : ℕ) (w p : Bool) (C : Child) :
    batchPart N d t m l a r w p C =
    let z := feedOf N C t a r
    z.1 ++ correction N t m w p z.2 (cut N t m l a r) := by
  obtain ⟨hx,hy⟩ := feedJobs hd he t m w p C
  simp only [batchPart,hx,hy,cutJobEq (by omega : a ≤ r),correction]

def batchStep (N d D m : ℕ) (w p : Bool) (C : Child) (j : ℕ) (prev : Array Stack) :=
  let a := j*d
  let r := (j+1)*d
  let l := a/D*D
  Array.ofFn fun k : Fin (bins N m) =>
    let t := representative N m k.val
    let v := batchPart N d t m l a r w p C
    if l = a then v else mergeStack (prev.getD k.val []) v

def batchLevel (N d D : ℕ) (w p : Bool) (C : Child) :=
  scan #[] (batchStep N d D (localScale N d) w p C) (N.sqrt/d)

theorem batchLevelEq (hd : leafM N ∣ d) (D : ℕ) (w p : Bool) (C : Child) :
    batchLevel N d D w p C = materialize N d D (localScale N d) w p (feedOf N C) := by
  unfold batchLevel materialize
  congr 1
  funext j prev
  unfold batchStep roll
  dsimp only
  apply congrArg Array.ofFn
  funext k
  rw [batchPartEq hd (Nat.succ_mul j d).symm]

def pickChild (N u d : ℕ) (T : Rows) : Child := if reuseAt N u d then some (u,T) else none

theorem batchAdvance (hd : leafM N ∣ d) (u D : ℕ) (w p : Bool) (T : Rows) :
    batchLevel N d D w p (pickChild N u d T) = advance N u d D w p T := by
  rw [batchLevelEq hd,advance,pickChild]
  split <;> rfl

def batchBanks (N : ℕ) (w p : Bool) : Banks :=
  let L := balanced N
  let lo := batchLevel N L.leaf L.mid w p none
  let mi := batchLevel N L.mid L.top w p (pickChild N L.leaf L.mid lo)
  let hi := batchLevel N L.top 0 w p (pickChild N L.mid L.top mi)
  ⟨hi,mi,lo⟩

theorem batchBanksEq (N : ℕ) (w p : Bool) : batchBanks N w p = rollBanks N w p := by
  let L := balanced N
  have hm : leafM N ∣ L.mid := L.divides
  have ht := hm.trans L.divides'
  unfold batchBanks rollBanks
  dsimp only
  rw [batchAdvance ht,batchAdvance hm,batchLevelEq (show leafM N ∣ (balanced N).leaf from dvd_refl _)]
  rfl

def batchAll (N : ℕ) : Prepared :=
  ⟨both (fun w => both (batchBanks N w)),both (fillCache N)⟩

theorem batchAllEq (N : ℕ) : batchAll N = rollAll N := by
  simp only [batchAll,rollAll,both,batchBanksEq]

def levelJobs (N d : ℕ) (C : Child) :=
  ∑ _j ∈ range (N.sqrt/d), ∑ _k ∈ range (bins N (localScale N d)),
    ((range (jobCount N d C)).card + 2)

theorem levelJobsEq (N d : ℕ) (C : Child) :
    levelJobs N d C = localSlots N d * (jobCount N d C + 2) := by
  simp only [levelJobs,localSlots,bins,sum_const,card_range,smul_eq_mul,mul_assoc]

def bankJobs (N : ℕ) (B : Banks) :=
  let L := balanced N
  levelJobs N L.leaf none +
    levelJobs N L.mid (pickChild N L.leaf L.mid B.low) +
    levelJobs N L.top (pickChild N L.mid L.top B.mid)

theorem bankJobsEq (N : ℕ) (B : Banks) : 4*bankJobs N B = vectorJobs N := by
  have hh (u d : ℕ) (T : Rows) : jobCount N d (pickChild N u d T) =
      if reuseAt N u d then 1 else d/leafM N := by
    unfold pickChild
    split <;> rfl
  have hm : 0 < leafM N := (balanced N).pos
  have he : jobCount N (balanced N).leaf none = 1 := Nat.div_self hm
  simp only [bankJobs,levelJobsEq,hh,he,vectorJobs,updates,feedsAt]
  ring

end Rectangles.Analysis.Line
