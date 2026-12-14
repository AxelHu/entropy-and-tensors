import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Instances

/-! # Transport of intrinsic site axes

A change identifying full diagonal operator algebras permutes their
coordinate lines. The second lemma formalizes the general additive edge
step after taking four-corner ratios; no assumption of cyclic labels or
constant vertex types is needed.
-/

open scoped BigOperators
namespace CatalyticCodes.MonomialAxis

section Normalizer

variable {A B K : Type*} [Field K] [Fintype A] [Fintype B]

noncomputable def axis (a : A) (x : A) : K := open Classical in
  if a = x then 1 else 0

omit [Fintype A] in
private theorem axis_ne_zero (a : A) : axis (K := K) a ≠ 0 := by
  intro h
  have hh := congrFun h a
  simp [axis] at hh

/-- A linear isomorphism transporting the whole diagonal algebra is
monomial. The hypothesis is stated as an intertwining identity for each
target diagonal; preserving only one distinguished diagonal would fail. -/
theorem normalizer (T : (A → K) ≃ₗ[K] (B → K))
    (transport : ∀ d : B → K, ∃ c : A → K,
      ∀ f b, d b * T f b = T (fun a => c a * f a) b) :
    ∃ e : A ≃ B, ∃ κ : A → K, (∀ a, κ a ≠ 0) ∧
      ∀ f b, T f b = κ (e.symm b) * f (e.symm b) := by
  classical
  have exists_pivot (a : A) : ∃ b, T (axis a) b ≠ 0 := by
    by_contra! h
    have hT : T (axis a) = T 0 := by ext b; simp [h]
    exact axis_ne_zero a (T.injective hT)
  choose p hp using exists_pivot
  have vanishes (a : A) (b : B) (hb : b ≠ p a) : T (axis a) b = 0 := by
    obtain ⟨d,hd⟩ := transport (axis (p a))
    have coef : (fun a' => d a' * axis a a') = (d a) • axis a := by
      ext x
      by_cases h : a = x
      · subst x
        simp [axis]
      · simp [axis, h]
    have h₁ := hd (axis a) (p a)
    rw [coef, map_smul] at h₁
    simp only [axis, if_true, one_mul, Pi.smul_apply, smul_eq_mul] at h₁
    have h₂ : d a = 1 := mul_right_cancel₀ (hp a) (h₁.symm.trans (one_mul _).symm)
    have h₃ := hd (axis a) b
    rw [coef, map_smul] at h₃
    simpa only [axis, if_neg (Ne.symm hb), zero_mul, Pi.smul_apply, smul_eq_mul, h₂, one_mul]
      using h₃.symm
  let κ (a : A) := T (axis a) (p a)
  have hImage (a : A) : T (axis a) = κ a • axis (p a) := by
    ext b
    by_cases h : b = p a
    · subst b
      simp [κ, axis]
    · simp [vanishes a b h, axis, Ne.symm h]
  have p_inj : Function.Injective p := by
    intro a a' ha
    by_contra hc
    have hT : T (κ a' • axis a) = T (κ a • axis a') := by
      simp only [map_smul, hImage, smul_smul, ha, mul_comm (κ a') (κ a)]
    have h := congrFun (T.injective hT) a
    simp [axis, Ne.symm hc] at h
    exact hp a' h
  have expansion (f : A → K) : (∑ a : A, f a • axis a) = f := by
    ext a
    simp [axis, Finset.sum_apply, apply_ite]
  have p_surj : Function.Surjective p := by
    intro b
    obtain ⟨f, hf⟩ := T.surjective (axis b)
    by_contra! h
    have hzero : T f b = 0 := by
      rw [← expansion f, map_sum, Finset.sum_apply]
      simp [hImage, axis, h]
    rw [hf] at hzero
    simp [axis] at hzero
  let e := Equiv.ofBijective p ⟨p_inj, p_surj⟩
  refine ⟨e, κ, hp, fun f b => ?_⟩
  conv_lhs => rw [← e.apply_symm_apply b]
  generalize e.symm b = a
  change T f (p a) = κ a * f a
  calc
    T f (p a) = ∑ a', f a' * T (axis a') (p a) := by
      nth_rw 1 [← expansion f]
      simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    _ = κ a * f a := by
      rw [Finset.sum_eq_single a]
      · exact mul_comm _ _
      · intro a' _ hn
        have hpne : p a ≠ p a' := fun hh => hn (p_inj hh.symm)
        rw [vanishes a' _ hpne, mul_zero]
      · simp

end Normalizer

section Edges

variable {A₁ A₂ B₁ B₂ R : Type*}
variable [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup R]

/-- Translation of relabelled zero, as an equivalence of underlying sets. -/
def centered (s : A₁ ≃ B₁) : A₁ ≃ B₁ :=
  s.trans (Equiv.subRight (s 0))

private theorem add_of_recovered_pairing
    (X : A₁ →+ A₂ →+ R) (Y : B₁ →+ B₂ →+ R)
    (s : A₁ → B₁) (t : A₂ → B₂)
    (ht : Function.Surjective t) (hY : Function.Injective Y)
    (compare : ∀ a b, X a b = Y (s a) (t b)) (a a' : A₁) :
    s (a+a') = s a + s a' := by
  apply hY
  ext b
  obtain ⟨b,rfl⟩ := ht b
  rw [map_add, AddMonoidHom.add_apply, ← compare, ← compare, ← compare, map_add,
    AddMonoidHom.add_apply]

/-- If a four-corner comparison identifies the pairings after centering
two vertex permutations, each centered permutation is additive. -/
theorem centered_isometries
    (X : A₁ →+ A₂ →+ R) (Y : B₁ →+ B₂ →+ R)
    (s : A₁ ≃ B₁) (t : A₂ ≃ B₂)
    (hY : Function.Injective Y) (hYflip : Function.Injective (AddMonoidHom.flip Y))
    (compare : ∀ a b, X a b = Y (s a - s 0) (t b - t 0)) :
    ∃ (s' : A₁ ≃+ B₁) (t' : A₂ ≃+ B₂),
      (∀ a, s' a = s a - s 0) ∧ (∀ b, t' b = t b - t 0) ∧
        ∀ a b, X a b = Y (s' a) (t' b) := by
  let s' : A₁ ≃+ B₁ :=
    { centered s with
      map_add' := add_of_recovered_pairing X Y (centered s) (centered t) (centered t).surjective hY compare }
  let t' : A₂ ≃+ B₂ :=
    { centered t with
      map_add' := add_of_recovered_pairing (.flip X) (.flip Y) (centered t) (centered s)
        (centered s).surjective hYflip (fun b a => compare a b) }
  exact ⟨s',t',fun _ => rfl,fun _ => rfl,compare⟩

end Edges

end CatalyticCodes.MonomialAxis

#print axioms CatalyticCodes.MonomialAxis.normalizer
#print axioms CatalyticCodes.MonomialAxis.centered_isometries
