import BlockFallback
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d D r m a : ℕ}

inductive Job where
  | whole (a b : ℕ)
  | focused (k l r : ℕ)

def runJob (N t m : ℕ) (w p : Bool) : Job → Fin 94 → ℂ
  | .whole x y => nodeValues N t m w p (Ioc x y)
  | .focused k l r => nodeValues N t m w p (cluster N t k l r)

theorem clipCluster (ha : a ≤ r) (N s m l : ℕ) :
    cluster N s m l a = (cluster N s m l r).filter (fun i => i ≤ a) := by
  ext i
  rw [mem_filter]
  constructor
  · intro h
    obtain ⟨hl,hi⟩ := mem_Ioc.mp (clusterWithin h)
    refine ⟨?_,hi⟩
    by_contra hn
    have hu : i ∈ outside N s m l r := mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hl,hi.trans ha⟩,hn⟩
    exact (mem_sdiff.mp ((outsideClip ha hi).mpr hu)).2 h
  · rintro ⟨h,hi⟩
    by_contra hn
    have hl := (mem_Ioc.mp (clusterWithin h)).1
    have hu : i ∈ outside N s m l a := mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hl,hi⟩,hn⟩
    exact (mem_sdiff.mp ((outsideClip ha hi).mp hu)).2 h

theorem cutJobEq (ha : a ≤ r) (N s m l : ℕ) (w p : Bool) :
    runJob N s m w p (.focused m l r) - runJob N s m w p (.focused m l a) =
      nodeValues N s m w p (cut N s m l a r) := by
  have hh : cluster N s m l a ⊆ cluster N s m l r := by
    rw [clipCluster ha]; exact filter_subset ..
  have he : cluster N s m l r \ cluster N s m l a = cut N s m l a r := by
    ext i
    have hx : i ∈ cluster N s m l r → i ≤ r := fun hi => (mem_Ioc.mp (clusterWithin hi)).2
    rw [clipCluster ha,mem_sdiff,mem_filter,cut,mem_inter,mem_Ioc]
    by_cases h : i ∈ cluster N s m l r
    · simp [h,hx h]
    · simp [h]
  rw [runJob,runJob,nodeValues,nodeValues,← sum_sdiff_eq_sub hh,he]; rfl

def wholeAt (N a j : ℕ) := Job.whole (a+j*leafM N) (a+(j+1)*leafM N)

theorem wholeEq (N s m a : ℕ) (w p : Bool) (n : ℕ) :
    ∑ j ∈ range n, runJob N s m w p (wholeAt N a j) =
      nodeValues N s m w p (Ioc a (a+n*leafM N)) := by
  induction n with
  | zero => simp [nodeValues]
  | succ n ih =>
    let b := a+n*leafM N
    let r := a+(n+1)*leafM N
    have ha : a ≤ b := by unfold b; omega
    have hr : b ≤ r := by unfold b r; rw [Nat.succ_mul]; omega
    have he : Ioc a r = Ioc a b ∪ Ioc b r := by ext i; simp only [mem_union,mem_Ioc]; omega
    have hd : Disjoint (Ioc a b) (Ioc b r) :=
      disjoint_left.mpr fun _ h h' => (not_lt.mpr (mem_Ioc.mp h).2) (mem_Ioc.mp h').1
    rw [sum_range_succ,ih,he,nodeValues,nodeValues,sum_union hd]
    rfl

abbrev Child := Option (ℕ × Rows)
def feedOf (N : ℕ) : Child → Supply
  | none => fromBase
  | some (u,T) => fromRows N u (localScale N u) T
def inheritedAt (N t r : ℕ) : Child → Stack
  | none => []
  | some (u,T) => (T.getD (r/u) #[]).getD (cellNumber N t (localScale N u)) []
def jobCount (N d : ℕ) : Child → ℕ
  | none => d/leafM N
  | some _ => 1
def jobAt (N a r : ℕ) : Child → ℕ → Job
  | none => wholeAt N a
  | some (u,_) => fun _ => .focused (localScale N u) a r

theorem feedJobs (hd : leafM N ∣ d) (he : a+d = r) (t m : ℕ) (w p : Bool) (C : Child) :
    inheritedAt N t r C = (feedOf N C t a r).1 ∧
    ∑ j ∈ range (jobCount N d C), runJob N t m w p (jobAt N a r C j) =
      nodeValues N t m w p (feedOf N C t a r).2 := by
  rcases C with _|⟨u,T⟩
  · refine ⟨rfl,?_⟩
    rw [jobCount,jobAt,wholeEq,Nat.div_mul_cancel hd,he]; rfl
  · exact ⟨rfl,by rw [jobCount,sum_range_one]; rfl⟩

end Rectangles.Analysis.Line
