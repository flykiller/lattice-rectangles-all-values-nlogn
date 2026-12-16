import FastCyclicReport
import PaperTarget
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

open Rectangles.Paper (Word wrap alu)
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

-- Positive and negative parts in separate unsigned words, as in T06.value.
def parts (w : ℕ) (x : ℤ) := (wrap w x.toNat,wrap w (-x).toNat)
def readZ (p : Word w × Word w) : ℤ := (p.1.val:ℤ)-p.2.val

theorem wrapSmall {x : ℤ} (h : Small e x) (hw : e < w) :
    (wrap w x.toNat).val = x.toNat ∧ (wrap w (-x).toNat).val = (-x).toNat := by
  have hp : (0:ℤ) < 2^w := by positivity
  have hh : |x| < (2:ℤ)^w := lt_of_le_of_lt h (pow_lt_pow_right₀ (by decide) hw)
  have := abs_lt.mp hh
  have ha : x.toNat < 2^w := by exact_mod_cast (show (x.toNat:ℤ) < 2^w by omega)
  have hb : (-x).toNat < 2^w := by exact_mod_cast (show ((-x).toNat:ℤ) < 2^w by omega)
  exact ⟨Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb⟩

theorem readParts {x : ℤ} (h : Small e x) (hw : e < w) : readZ (parts w x) = x := by
  obtain ⟨ha,hb⟩ := wrapSmall h hw
  simp only [readZ,parts,ha,hb]
  omega

theorem ltWord (hw : 2 ≤ w) (a b : Word w) :
    (alu .lt a b).val = 1 ↔ a.val < b.val := by
  have hp : 2 < 2^w := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hw)
  simp only [alu,wrap]
  split <;> simp [*,Nat.mod_eq_of_lt (by omega : 1 < 2^w)]

-- Fixed comparisons for the early exits and the exact tie convention.
def testWord (w : ℕ) (x y : ℤ) : Bool :=
  if (alu .lt (wrap w 1) (parts w x).1).val = 1 then true
  else if (alu .lt (wrap w 1) (parts w x).2).val = 1 then false
  else decide ((alu .lt (parts w y).2 (wrap w 2)).val = 1)

theorem testWordEq {x y : ℤ} (hx : Small e x) (hy : Small e y) (hw : e < w) (h2 : 2 ≤ w) :
    testWord w x y = if 1 < x then true else if x < -1 then false else decide (-1 ≤ y) := by
  obtain ⟨ha,hb⟩ := wrapSmall hx hw
  have hc := (wrapSmall hy hw).2
  have hp : 2 < 2^w := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) h2)
  have h1 : (wrap w 1).val = 1 := Nat.mod_eq_of_lt (by omega)
  have ht : (wrap w 2).val = 2 := Nat.mod_eq_of_lt hp
  simp only [testWord,parts,ltWord h2,ha,hb,hc,h1,ht,
    show 1 < x.toNat ↔ 1 < x by omega,show 1 < (-x).toNat ↔ x < -1 by omega,
    show (-y).toNat < 2 ↔ -1 ≤ y by omega]

def wordFactor (n : ℕ) := 16*coefficient n+1200
def widthAt (n N : ℕ) := wordFactor n*precision N

theorem capacity (n N : ℕ) : 16*limit n N+1200 ≤ widthAt n N := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have := linear n N
  rw [widthAt,wordFactor,add_mul,mul_assoc]
  omega

theorem signWord (h : Sign (limit n N) n u) :
    testWord (widthAt n N) (u.eval 3).1 (u.eval (depth n u+2)).1 = nonneg n u := by
  have hw := capacity n N
  have ha := vector h.quick.out.2.2 le_rfl
  have hb := vector h.slow.out.2.2 le_rfl
  exact testWordEq ha.1 hb.1 (by omega) (by omega)

theorem readVector {s : VecZ} (h : VectorFits e s) (hw : e < w) :
    (readZ (parts w s.1),readZ (parts w s.2)) = s := by
  rw [readParts h.1 hw,readParts h.2 hw]

theorem storedWord (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N)
    (hk : k ≤ N.sqrt) (hd : d = 1 ∨ d = 2) (p : Bool) (s : Fin orders) :
    let T := build N d
    let V := Series.fetch (if p then T.weighted else T.plain) ⟨a,i,j,k⟩ s
    let W := widthAt orders N
    (readZ (parts W V.1),readZ (parts W V.2)) = V := by
  have h : build N d = tables orders N d rfl := by
    have hh (n : ℕ) (hn : n = orders) : tables n N d hn = tables orders N d rfl := by
      subst n; rfl
    exact hh _ _
  rw [h]
  have hw := capacity orders N
  rw [limit,Nat.mul_succ] at hw
  have he := (columnFits rfl ha hi hj hk hd p s).2
  exact readVector (vector (stored rfl ha hi hj hk hd p s) le_rfl) (by omega)

