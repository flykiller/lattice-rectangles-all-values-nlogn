import FastCyclicTrace
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

theorem clogCap (h : Cap a e) : Nat.clog 2 a ≤ e :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h

theorem Budget.log (h : Budget u e) : Nat.clog 2 (u.bound+1) ≤ e+1 :=
  (clogCap (h.cap.plus capOne)).trans (by omega)

theorem signed {x : ℤ} (h : |x| ≤ (2:ℤ)^e) : Budget (intCode x) (e+3) := by
  have := abs_le.mp h
  have hp : (0:ℤ) ≤ 2^e := by positivity
  have ha : x.toNat ≤ 2^e := by exact_mod_cast (show (x.toNat:ℤ) ≤ 2^e by omega)
  have hb : (-x).toNat ≤ 2^e := by exact_mod_cast (show ((-x).toNat:ℤ) ≤ 2^e by omega)
  exact ((lit (e:=e) ha).minus (lit (e:=e) hb)).widen (by omega)

-- Calls made by the two branches of nonneg, including the slow path on ties.
structure Sign (w n : ℕ) (u : Code) : Prop where
  separation : depth n u + 2 ≤ w
  quick : Trace w 3 u
  slow : Trace w (depth n u+2) u

theorem sign (h : Budget u e) (hw : (e+1)*(4*n) + e+3 ≤ w) :
    Sign w n u := by
  have hd : depth n u ≤ (e+1)*(4*n) := Nat.mul_le_mul_right _ h.log
  exact ⟨by omega,h.run (by omega),h.run (by omega)⟩

def cmp (u v : Code) (x : ℤ) := sub (mul (num 2) u) (mul (intCode (2*x-1)) v)

-- Follow precisely the recursive calls of locate. In particular no certificate
-- for an unbounded or arbitrarily chosen integer comparison is needed.
def Walk (w n : ℕ) (u v : Code) : ℕ → ℤ → ℤ → Prop
  | 0,_,_ => True
  | k+1,l,r =>
    if l < r then
      let g := (l+r+1)/2
      Sign w n (cmp u v g) ∧
        if nonneg n (cmp u v g) then Walk w n u v k g r else Walk w n u v k l (g-1)
    else True

theorem walk {l r : ℤ} (hl : -(m:ℤ)-1 ≤ l) (hr : r ≤ (m:ℤ)+1) (hlr : l ≤ r)
    (h : ∀ x : ℤ, -(m:ℤ)-1 ≤ x → x ≤ (m:ℤ)+1 → Sign w n (cmp u v x)) :
    Walk w n u v k l r ∧
    let x := locate (fun x => nonneg n (cmp u v x)) k l r
    l ≤ x ∧ x ≤ r := by
  induction k generalizing l r with
  | zero => simp only [Walk,locate]; exact ⟨trivial,le_rfl,hlr⟩
  | succ k ih =>
    rw [Walk,locate]
    by_cases hlt : l < r
    · simp only [ite_eq_left hlt]
      refine ⟨⟨h _ (by omega) (by omega),?_⟩,?_⟩
      · split
        · exact (ih (l:=(l+r+1)/2) (by omega) hr (by omega)).1
        · exact (ih hl (r:=(l+r+1)/2-1) (by omega) (by omega)).1
      · split
        · have g := (ih (l:=(l+r+1)/2) (by omega) hr (by omega)).2
          exact ⟨le_trans (by omega) g.1,g.2⟩
        · have g := (ih hl (r:=(l+r+1)/2-1) (by omega) (by omega)).2
          exact ⟨g.1,le_trans g.2 (by omega)⟩
    · simp only [ite_eq_right hlt]; exact ⟨trivial,le_rfl,hlr⟩

structure RoundFits (w n : ℕ) (u v : Code) (m : ℕ) : Prop where
  steps : Nat.clog 2 (2*(m+1)+1) ≤ w
  checks : Walk w n u v (Nat.clog 2 (2*(m+1)+1)) (-(m:ℤ)-1) (m+1)
  result : |nearest n u v m| ≤ (m:ℤ)+1

theorem roundFits (hu : Budget u e) (hv : Budget v e) (hm : Cap m e)
    (hw : (2*e+21)*(4*n)+(2*e+20)+3 ≤ w) : RoundFits w n u v m := by
  have hc : ∀ x : ℤ, -(m:ℤ)-1 ≤ x → x ≤ (m:ℤ)+1 → Sign w n (cmp u v x) := by
    intro x h1 h2
    have hh : (m:ℤ) ≤ 2^e := by exact_mod_cast (show m ≤ 2^e from hm)
    have hx : |2*x-1| ≤ (2:ℤ)^(e+3) := by
      have hp : (1:ℤ) ≤ 2^e := one_le_pow₀ (by decide)
      rw [abs_le,pow_add]; omega
    apply sign (e:=2*e+20) _ hw
    exact (((lit capTwo).times hu).minus ((signed hx).times hv)).widen (by omega)
  have hg := walk (k:=Nat.clog 2 (2*(m+1)+1)) le_rfl le_rfl (by omega) hc
  refine ⟨(clogCap ((capTwo.times (hm.plus capOne)).plus capOne)).trans (by omega),
    hg.1,abs_le.mpr ⟨?_,hg.2.2⟩⟩
  rw [neg_add,← sub_eq_add_neg]
  exact hg.2.1

def probe (d : ℕ) (u : Code) (i : ℕ) := sub (num ((2^i*d)^2)) u

def Scan (w n d : ℕ) (u : Code) : ℕ → Prop
  | 0 => True
  | k+1 => Sign w n (probe d u k) ∧
      (nonneg n (probe d u k) = true → Scan w n d u k)

theorem scan (h : ∀ i < k, Sign w n (probe d u i)) :
    Scan w n d u k ∧ first (fun i => nonneg n (probe d u i)) k ≤ k := by
  induction k with
  | zero => exact ⟨trivial,le_rfl⟩
  | succ k ih =>
    have g := ih (fun i hi => h i (by omega))
    rw [Scan,first]
    exact ⟨⟨h _ (by omega),fun _ => g.1⟩,by split; exact g.2.trans (Nat.le_succ _); exact le_rfl⟩

structure BitsFits (w n d : ℕ) (u : Code) (e : ℕ) : Prop where
  steps : Nat.clog 2 (u.bound+1) ≤ e+1
  checks : Scan w n d u (Nat.clog 2 (u.bound+1))
  result : bits n d u ≤ e+1

theorem bitsFits (hu : Budget u e) (hd : Cap d e)
    (hw : (4*e+4)*(4*n)+(4*e+3)+3 ≤ w) : BitsFits w n d u e := by
  have hs : ∀ i < Nat.clog 2 (u.bound+1), Sign w n (probe d u i) := by
    intro i hi
    have hb := hu.log
    have hc := (show Cap (2^i) i from le_rfl).times hd
    apply sign (e:=4*e+3) _ hw
    unfold probe
    rw [pow_two]
    exact ((lit (hc.times hc)).minus hu).widen (by omega)
  have hh := scan hs
  exact ⟨hu.log,hh.1,hh.2.trans hu.log⟩

