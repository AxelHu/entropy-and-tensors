import CountableCorner.Idempotent
import CountableCorner.Extraction

/-! Stabilization is witnessed by an ideal of local multipliers. -/
namespace CountableCorner
open LayerCriterion Chase
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {t : ℕ → R}

def stable (t : ℕ → R) (ht : Shrinking t) : Ideal R where
  carrier := {r | ∃ n, ∀ k, t k ∣ r*t n}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨l,q⟩
    exact ⟨max n l,fun k => by
      rw [add_mul]
      exact dvd_add (dvd_trans (h k) (mul_dvd_mul_left x (ht _ _ (le_max_left n l))))
        (dvd_trans (q k) (mul_dvd_mul_left y (ht _ _ (le_max_right n l))))⟩
  smul_mem' := by
    rintro r x ⟨n,h⟩
    exact ⟨n,fun k => by rw [smul_eq_mul,mul_assoc];exact dvd_mul_of_dvd_right (h k) _⟩

lemma local_stable (d : RegularPowers R) (g : Principal m) (hm : m.IsPrime)
    (h : Component m) (ht : Shrinking t) : h.e ∈ stable t ht := by
  obtain ⟨p,hp,u⟩ := g
  have b (a : R) (ha : a ∈ m) : p ∣ h.e * a := by
    obtain ⟨s,ns,w⟩ := u a ha
    exact dvd_trans w (mul_dvd_mul_right (h.full _ ns) _)
  obtain ⟨s,ns,k,l⟩ := kill_pow d hm hp
  obtain ⟨r,hr⟩ := h.full _ ns.1
  have z : h.e * p^k = 0 := by rw [hr,mul_right_comm,l,zero_mul]
  by_contra n
  have w : ∀ i, ∃ j, ¬ t j ∣ h.e*t i := by
    intro i
    by_contra! w
    exact n ⟨i,w⟩
  have all (v : ℕ) : ∃ i, p^v ∣ h.e*t i := by
    induction v with
    | zero => exact ⟨0,by simp⟩
    | succ v ih =>
      obtain ⟨i,a,ha⟩ := ih
      obtain ⟨j,q⟩ := w i
      refine ⟨j,?_⟩
      by_contra y
      apply q
      have f := h.compare_power p b v (t j) y
      exact dvd_trans f ⟨a,by rw [mul_assoc,←ha,←mul_assoc,h.idem]⟩
  obtain ⟨i,a,ha⟩ := all k
  obtain ⟨j,wj⟩ := w i
  apply wj
  rw [show h.e*t i = 0 by
    calc
      _ = h.e*(h.e*t i) := by rw [←mul_assoc,h.idem]
      _ = 0 := by rw [ha,←mul_assoc,z,zero_mul]]
  exact dvd_zero _

theorem dcc (d : RegularPowers R) (g : ∀ m : Ideal R, m.IsMaximal → Principal m)
    (f : (Gap.Maxs R).Finite) : Stops R := by
  intro t ht
  have k : stable t ht = ⊤ := by
    by_contra n
    obtain ⟨m,hm,u⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨e⟩ := projected d f hm
    exact e.outside (u (local_stable d (g m hm) hm.isPrime e ht))
  obtain ⟨i,w⟩ := (show (1:R) ∈ stable t ht by rw [k];trivial)
  exact ⟨i,by simpa using w⟩

end
end CountableCorner
