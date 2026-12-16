import FastGenerator
namespace Rectangles.Analysis.Digits.Fast.Blue
open Line Line.Fixed Line.ZTransform Poles Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- One output row of a two-by-n transform, using two batched cyclic convolutions.
def pairRow (n A B b : ℕ) (f g : Bool → ℕ → Code) (r : Bool) :=
  let v := cyclic n A B b (f false) (g r)
  let w := cyclic n A B b (f true) (g (!r))
  Array.ofFn fun k : Fin n => load v.data k.val + load w.data k.val

section
open scoped Classical
variable {e n A B k : ℕ} {a t : U e}

def coord (t a : U e) (r : Bool) (i : ℕ) := (if r then t else 1) * a^i

noncomputable def domain (n : ℕ) := (univ : Finset Bool) ×ˢ range n

structure PairChart (e n : ℕ) (t a : U e) : Prop where
  period : a^n = 1
  sign : t*t = 1
  unique : Set.InjOn (fun p : Bool × ℕ => coord t a p.1 p.2) (↑(domain n))
  full : ∀ u ∈ units e, ∃ p ∈ domain n, coord t a p.1 p.2 = u

theorem difference (h : PairChart e n t a) (r s : Bool) {i : ℕ} (hi : i < n) (k : ℕ) :
    (coord t a s i)⁻¹ * coord t a r k =
      coord t a (if s then !r else r) ((n+k-i)%n) := by
  have red (j : ℕ) : a^(j%n) = a^j := by
    conv_rhs => arg 2; rw [← Nat.mod_add_div j n]
    rw [pow_add,pow_mul,h.period,one_pow,mul_one]
  rw [inv_mul_eq_iff_eq_mul]
  have hx : a^i * a^((n+k-i)%n) = a^k := by
    rw [red,← pow_add,Nat.add_sub_of_le (by omega : i ≤ n+k),pow_add,h.period,one_mul]
  unfold coord
  rw [mul_mul_mul_comm,hx]
  cases s <;> cases r <;> simp [h.sign]

theorem pairEq (he : 0 < e) (h : PairChart e n t a) (X Y : U e → ℂ) (r : Bool) (k : ℕ) :
    convolve X Y (coord t a r k) =
      circle n (fun i => X (coord t a false i)) (fun i => Y (coord t a r i)) k +
      circle n (fun i => X (coord t a true i)) (fun i => Y (coord t a (!r) i)) k := by
  let v := fun p : Bool × ℕ => X (coord t a p.1 p.2) *
    Y (coord t a (if p.1 then !r else r) ((n+k-p.2)%n))
  have hh : ∑ p ∈ domain n, v p = convolve X Y (coord t a r k) := by
    apply sum_bij (fun p _ => coord t a p.1 p.2)
    · exact fun _ _ => memUnits he _
    · exact fun _ hp _ hq eq => h.unique hp hq eq
    · intro u hu
      obtain ⟨p,hp,hq⟩ := h.full u hu
      exact ⟨p,hp,hq⟩
    · intro p hp
      rw [difference h _ _ (mem_range.mp (mem_product.mp hp).2)]
  rw [← hh,domain,Finset.sum_product,Fintype.sum_bool,add_comm]
  rfl

theorem pairGood (he : 0 < e) (h : PairChart e n t a) (b : ℕ)
    {X Y : U e → ℂ} {f g : Bool → ℕ → Code}
    (hx : ∀ r, Signal n A (f r) (fun i => X (coord t a r i)))
    (hy : ∀ r, Signal n B (g r) (fun i => Y (coord t a r i)))
    (r : Bool) (hk : k < n) :
    ‖unpack b (load (pairRow n A B b f g r) k) - convolve X Y (coord t a r k)‖ ≤
      2 * stepSize b := by
  rw [pairRow,loadFn _ hk,unpackAdd,pairEq he h,add_sub_add_comm,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (cyclicGood b (hx false) (hy r) hk)
    (cyclicGood b (hx true) (hy (!r)) hk))

end
end Rectangles.Analysis.Digits.Fast.Blue
