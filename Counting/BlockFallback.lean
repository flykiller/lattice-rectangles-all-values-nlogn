import BlockCount
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d u : ℕ}

theorem scalePower (N : ℕ) {e : ℕ} (he : d = 2^e) : ∃ t : ℕ, localScale N d = 2^t := by
  unfold localScale
  rcases le_total (baseScale N) d with h|h
  · rw [max_eq_right h]; exact ⟨_,he⟩
  rw [max_eq_left h]
  exact ⟨9+(precision N+9)/10*2,by rw [pow_add,pow_mul]; rfl⟩

theorem noReuseSmall (hn : 2^32 ≤ N) {x y : ℕ} (hx : u = 2^x) (hy : d = 2^y)
    (hgap : y ≤ x+5 → y ≤ 2*Nat.clog 2 N.sqrt/5+12) (h : ¬ reuseAt N u d) :
    localScale N d ≤ 327680*leafM N := by
  obtain ⟨i,hi⟩ := scalePower N hx
  obtain ⟨j,hj⟩ := scalePower N hy
  have he : localScale N d < 40*localScale N u := by
    by_contra! hh
    apply h
    refine ⟨?_,hh⟩
    have hu : localScale N u ≤ localScale N d := by omega
    rw [hi,hj] at hu ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu)
  have hb : baseScale N ≤ 8192*leafM N := scaleRatio hn
  have hd : d < 40*localScale N u := lt_of_le_of_lt (le_max_right _ _) he
  refine max_le (by omega) ?_
  unfold localScale at hd
  rcases max_choice (baseScale N) u with h'|h' <;> rw [h'] at hd
  · omega
  have hu : y ≤ x+5 := by
    by_contra! hy'
    have hh := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show x+6 ≤ y by omega)
    rw [pow_add] at hh
    omega
  have hh := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (hgap hu)
  rw [pow_add] at hh
  change d ≤ 327680*2^(2*Nat.clog 2 N.sqrt/5)
  omega

theorem fallbackMid (hn : 2^32 ≤ N)
    (h : ¬reuseAt N (balanced N).leaf (balanced N).mid) :
    localScale N (balanced N).mid ≤ 327680*leafM N := by
  let q := Nat.clog 2 N.sqrt
  exact noReuseSmall hn (x:=2*q/5) (y:=3*q/5) rfl rfl (by unfold q; omega) h

theorem fallbackTop (hn : 2^32 ≤ N)
    (h : ¬reuseAt N (balanced N).mid (balanced N).top) :
    localScale N (balanced N).top ≤ 327680*leafM N := by
  let q := Nat.clog 2 N.sqrt
  exact noReuseSmall hn (x:=3*q/5) (y:=4*q/5) rfl rfl (by unfold q; omega) h

def feedsAt (N u d : ℕ) :=
  localSlots N d * (if reuseAt N u d then 1 else d/leafM N)

def vectorJobs (N : ℕ) :=
  let L := balanced N
  2*updates N + 4*(localSlots N L.leaf + feedsAt N L.leaf L.mid + feedsAt N L.mid L.top)

theorem feedBound (hn : 2^32 ≤ N) (hd : leafM N ≤ d)
    (hh : ¬reuseAt N u d → localScale N d ≤ 327680*leafM N) :
    feedsAt N u d ≤ 5242880*N := by
  unfold feedsAt
  split
  · rw [mul_one]
    exact (localSlotsBound hn hd).trans (by omega)
  · rename_i h
    calc
      _ ≤ (N.sqrt/d)*(16*N.sqrt*(327680*leafM N))*(d/leafM N) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hh h)))
      _ = 327680*16*N.sqrt*(N.sqrt/d)*(d/leafM N*leafM N) := by ring
      _ ≤ 327680*16*N.sqrt*(N.sqrt/d)*d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = 327680*Far.slots N d := by unfold Far.slots; ring
      _ ≤ _ := (Nat.mul_le_mul_left 327680 (Far.slotBound N d)).trans_eq (by ring)

theorem vectorLinear (hn : 2^32 ≤ N) : vectorJobs N ≤ 43585536*N := by
  let L := balanced N
  have hl := Nat.le_of_dvd L.midPos L.divides
  have hm := Nat.le_of_dvd L.topPos L.divides'
  have hu := updatesLinear hn
  have h1 := localSlotsBound hn (le_refl L.leaf)
  have h2 := feedBound hn hl (fallbackMid hn)
  have h3 := feedBound hn (hl.trans hm) (fallbackTop hn)
  change 2*updates N + 4*(localSlots N L.leaf + feedsAt N L.leaf L.mid + feedsAt N L.mid L.top) ≤ _
  linarith only [hu,h1,h2,h3]

end Rectangles.Analysis.Line
