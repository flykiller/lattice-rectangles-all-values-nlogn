import FlatCount
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s m l r d : ℕ}

theorem scaleRatio (hn : 2^32 ≤ N) : baseScale N ≤ 8192*(balanced N).leaf := by
  let q := Nat.clog 2 N.sqrt
  have hp : precision N ≤ 2*q+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have ht : N.sqrt ≤ 2^q := Nat.le_pow_clog (by decide) _
    rw [pow_add,mul_comm 2 q,pow_mul]
    have hu : N.sqrt < N.sqrt+1 := Nat.lt_succ_self _
    rw [Nat.sqrt_lt] at hu
    have hk : 3 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
    nlinarith [Nat.pow_le_pow_left ht 2]
  change 2^9*(2^((precision N+9)/10))^2 ≤ 2^13*2^(2*q/5)
  rw [← pow_mul,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
  omega

theorem localRatio (hn : 2^32 ≤ N) (hd : (balanced N).leaf ≤ d) :
    localScale N d ≤ 8192*d :=
  max_le ((scaleRatio hn).trans (Nat.mul_le_mul_left _ hd)) (by omega)

def localSlots (N d : ℕ) := (N.sqrt / d)*(16*N.sqrt*localScale N d)

theorem localSlotsBound (hn : 2^32 ≤ N) (hd : (balanced N).leaf ≤ d) :
    localSlots N d ≤ 131072*N := by
  calc
    _ ≤ (N.sqrt/d)*(16*N.sqrt*(8192*d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (localRatio hn hd))
    _ = 8192 * Far.slots N d := by unfold Far.slots; ring
    _ ≤ _ := by linarith only [Far.slotBound N d]

theorem localTotal (hn : 2^32 ≤ N) :
    let L := balanced N
    localSlots N L.top + localSlots N L.mid + localSlots N L.leaf ≤ 393216*N := by
  intro L
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  exact le_trans (Nat.add_le_add (Nat.add_le_add (localSlotsBound hn (h1.trans h2))
    (localSlotsBound hn h1)) (localSlotsBound hn le_rfl)) (by omega)

theorem scaleOnPath (N : ℕ) {b : ℕ} (hb : b ≤ N.sqrt) :
    let L := balanced N
    pickScale N L.top 0 b = localScale N L.top ∧
    pickScale N L.mid (b/L.top*L.top) b = localScale N L.mid ∧
    pickScale N L.leaf (b/L.mid*L.mid) b = localScale N L.leaf ∧
    pickScale N 0 (start L.leaf b) b = baseScale N := by
  intro L
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have ha (m : ℕ) (hm : 0 < m) : b-b/m*m ≤ m := by
    have := Nat.mod_add_div b m
    rw [mul_comm m] at this
    have := Nat.mod_lt b hm
    omega
  have he (d : ℕ) : 2*rad N*d ≤ 2*rad N*localScale N d :=
    Nat.mul_le_mul_left _ (le_max_right _ _)
  obtain ⟨hu,hv,hw,hx⟩ := levels N
  refine ⟨ite_eq_left ⟨le_rfl, (Nat.sub_le _ _).trans (hb.trans (hu.trans (he _)))⟩,
    ite_eq_left ⟨h2,(ha _ L.topPos).trans (hv.trans (he _))⟩,
    ite_eq_left ⟨h1.trans h2,(ha _ L.midPos).trans (hw.trans (he _))⟩,?_⟩
  have ht : b-start L.leaf b ≤ L.leaf := by
    have hh := Nat.mod_add_div (b-1) L.leaf
    rw [mul_comm L.leaf] at hh
    have := Nat.mod_lt (b-1) L.pos
    unfold start
    omega
  have hr : 1 ≤ rad N := Nat.one_le_pow _ _ (by decide)
  have hy : 2*rad N^2 ≤ 2*rad N*baseScale N := by
    apply le_trans (b:=baseScale N) (by unfold baseScale; omega)
    exact Nat.le_mul_of_pos_left _ (by omega)
  simp only [pickScale,localScale,max_eq_left (Nat.zero_le _)]
  exact ite_eq_left ⟨Nat.zero_le _,ht.trans (hx.trans hy)⟩

end Rectangles.Analysis.Line
