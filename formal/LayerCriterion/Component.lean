import LayerCriterion.Board
import LayerCriterion.Local

/-! Principal DCC supplies a projector supported only at a chosen maximal ideal.
No decomposition theorem for rings is required. -/
namespace LayerCriterion
open Submodule Chase
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

lemma minimal (d : Stops R) (s : Set R) (h : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, x ∣ y → y ∣ x := by
  classical
  by_contra! n
  have step (x : ↥s) : ∃ y : ↥s, x.val ∣ y.val ∧ ¬ y.val ∣ x.val := by
    obtain ⟨y,hy,p,q⟩ := n x.val x.property
    exact ⟨⟨y,hy⟩,p,q⟩
  choose next rel ne using step
  obtain ⟨x,hx⟩ := h
  let z : ℕ → ↥s := Nat.rec ⟨x,hx⟩ (fun _ a => next a)
  have shrink : Shrinking (fun i => (z i).val) := by
    intro i j h
    induction h with
    | refl => exact dvd_refl _
    | @step j _ ih => exact dvd_trans ih (rel (z j))
  obtain ⟨k,hk⟩ := d _ shrink
  exact ne (z k) (hk (k+1))

structure Component (m : Ideal R) where
  e : R
  outside : e ∉ m
  idem : e * e = e
  full : ∀ r ∉ m, r ∣ e

lemma component (d : Stops R) (hm : m.IsPrime) : Nonempty (Component m) := by
  obtain ⟨a,ha,min⟩ := minimal d {r | r ∉ m} ⟨1,hm.one_notMem⟩
  have k (r : R) (nr : r ∉ m) : a*r ∣ a :=
    min _ (hm.mul_notMem ha nr) (dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := k a ha
  have u : a*(a*b) = a := by simpa [mul_assoc] using hb.symm
  refine ⟨a*b, ?_, ?_, ?_⟩
  · intro h;exact ha (by rw [← u]; exact m.mul_mem_left _ h)
  · rw [← mul_assoc, mul_comm (a*b) a, u]
  · intro r nr;exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left _ _) (k r nr)) _

namespace Component
variable (c : Component m)

lemma compare (h : ChainAt m) (a b : R) : a ∣ c.e*b ∨ b ∣ c.e*a := by
  rcases h a b with ⟨s,ns,hs⟩|⟨s,ns,hs⟩
  · exact .inl (dvd_trans hs (mul_dvd_mul_right (c.full s ns) _))
  · exact .inr (dvd_trans hs (mul_dvd_mul_right (c.full s ns) _))

lemma nil (hm : m.IsPrime) (d : Stops R) {p : R} (hp : p ∈ m) :
    ∃ n : ℕ, c.e * p ^ n = 0 := by
  obtain ⟨n,h⟩ := d (fun k => p^k) (fun _ _ e => pow_dvd_pow p e)
  obtain ⟨b,hb⟩ := h (n+1)
  have ne : 1-p*b ∉ m := by
    intro k
    exact hm.one_notMem (by simpa using m.add_mem k (m.mul_mem_right b hp))
  obtain ⟨t,ht⟩ := c.full _ ne
  have z : (1-p*b) * p^n = 0 := by
    rw [sub_mul,one_mul,mul_comm (p*b),← mul_assoc, ← pow_succ,← hb,sub_self]
  exact ⟨n,by rw [ht,mul_comm _ t,mul_assoc,z,mul_zero]⟩

end Component

end
end LayerCriterion
