import EndToEnd
import ActiveCost
noncomputable section
namespace Rectangles.Analysis.Tree
open Finset
open scoped Classical

structure Layout where
  leaf : ℕ
  mid : ℕ
  top : ℕ
  pos : 0 < leaf
  divides : leaf ∣ mid
  divides' : mid ∣ top
  midPos : 0 < mid
  topPos : 0 < top

def start (m e : ℕ) := (e-1)/m*m

theorem startLe (m e : ℕ) : start m e ≤ e :=
  (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem aligned {a b : ℕ} (h : a ∣ b) (e : ℕ) : start b e ≤ start a e := by
  obtain ⟨k,rfl⟩ := h
  unfold start
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm a k,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

def segment (f : ℕ → ℂ) (l r : ℕ) := ∑ b ∈ Ioc l r, f b

theorem join (f : ℕ → ℂ) {a b c : ℕ} (h : a ≤ b) (g : b ≤ c) :
    segment f a b + segment f b c = segment f a c := by
  unfold segment
  rw [← sum_union (by rw [disjoint_left]; simp only [mem_Ioc]; intros; omega)]
  congr 1
  ext; simp only [mem_union,mem_Ioc]; omega

/-- A prefix of complete siblings is addressed by its right boundary.
    The partial leaf uses the original endpoint. -/
structure Tables where
  top : ℕ → ℂ
  mid : ℕ → ℂ
  low : ℕ → ℂ
  tail : ℕ → ℂ

def prepare (L : Layout) (f g h v : ℕ → ℂ) : Tables :=
  ⟨fun b => segment f 0 b,
   fun b => segment g (b/L.top*L.top) b,
   fun b => segment h (b/L.mid*L.mid) b,
   fun e => segment v (start L.leaf e) e⟩

def read (L : Layout) (T : Tables) (e : ℕ) :=
  if e = 0 then 0 else
    T.top (start L.top e) + T.mid (start L.mid e) +
    T.low (start L.leaf e) + T.tail e

def interval (L : Layout) (T : Tables) (l r : ℕ) :=
  if l ≤ r then read L T r - read L T (l-1) else 0

theorem parent {a b : ℕ} (ha : 0 < a) (h : a ∣ b) (e : ℕ) :
    start a e / b * b = start b e := by
  obtain ⟨k,rfl⟩ := h
  unfold start
  rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ ha, Nat.div_div_eq_div_mul]

theorem path (L : Layout) (f g h v : ℕ → ℂ) (e : ℕ) :
    read L (prepare L f g h v) e =
    segment f 0 (start L.top e) + segment g (start L.top e) (start L.mid e) +
      segment h (start L.mid e) (start L.leaf e) + segment v (start L.leaf e) e := by
  by_cases he : e = 0
  · simp [he,read,start,segment]
  simp only [read,ite_eq_right he,prepare,parent L.midPos L.divides',parent L.pos L.divides]

theorem exactPrefix (L : Layout) (f : ℕ → ℂ) (e : ℕ) :
    read L (prepare L f f f f) e = segment f 0 e := by
  rw [path,join f (Nat.zero_le _) (aligned L.divides' e),
    join f (Nat.zero_le _) (aligned L.divides e),join f (Nat.zero_le _) (startLe _ _)]

theorem exactInterval (L : Layout) (f : ℕ → ℂ) {l : ℕ} (hl : 0 < l) (r : ℕ) :
    interval L (prepare L f f f f) l r = ∑ b ∈ Icc l r, f b := by
  unfold interval
  split
  · rename_i h
    rw [exactPrefix,exactPrefix,sub_eq_iff_eq_add',← join f (Nat.zero_le _) (by omega : l-1 ≤ r)]
    rw [show (∑ b ∈ Icc l r, f b) = segment f (l-1) r by
      unfold segment; congr 1; ext; simp only [mem_Icc,mem_Ioc]; omega]
  · rename_i h
    simp [Icc_eq_empty_of_lt (by omega : r < l)]

def close (ε : ℝ) (f g : ℕ → ℂ) := ∀ b, ‖g b - f b‖ ≤ ε

theorem segError {ε : ℝ} {f g : ℕ → ℂ} (h : close ε f g) {a b : ℕ} (hab : a ≤ b) :
    ‖segment g a b - segment f a b‖ ≤ ((b:ℝ)-a)*ε := by
  rw [segment,segment,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq ?_)
  rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub hab]

theorem prefixError (L : Layout) {ε : ℝ} {f g h v w : ℕ → ℂ}
    (hg : close ε f g) (hh : close ε f h) (hv : close ε f v) (hw : close ε f w) (e : ℕ) :
    ‖read L (prepare L g h v w) e - read L (prepare L f f f f) e‖ ≤ e*ε := by
  rw [path,path,add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
  have h1 := segError hg (Nat.zero_le (start L.top e))
  have h2 := segError hh (aligned L.divides' e)
  have h3 := segError hv (aligned L.divides e)
  have h4 := segError hw (startLe L.leaf e)
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h1 h2) h3) h4).trans_eq ?_
  push_cast
  ring

theorem intervalError (L : Layout) {ε : ℝ} (he : 0 ≤ ε) {f g h v w : ℕ → ℂ}
    (hg : close ε f g) (hh : close ε f h) (hv : close ε f v) (hw : close ε f w)
    {l r K : ℕ} (hl : 0 < l) (hr : r ≤ K) :
    ‖interval L (prepare L g h v w) l r - ∑ b ∈ Icc l r, f b‖ ≤ 2*K*ε := by
  rw [← exactInterval L f hl,interval,interval]
  split
  · rename_i hle
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (prefixError L hg hh hv hw r)
      (prefixError L hg hh hv hw (l-1))).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r+(l-1) ≤ 2*K by omega)) he
  · simp; positivity

end Rectangles.Analysis.Tree
