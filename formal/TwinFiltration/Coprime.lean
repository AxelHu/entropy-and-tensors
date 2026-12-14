import TwinFiltration.Aggregate

/-! Primary pieces and their individual cost charges. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
universe w v j
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  {W : Type w} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution
open LayerCriterion BiasCompression

variable {q : ι → ℕ} {a b : ℕ}

lemma join [∀ i, Finite (X i)] (co : a.Coprime b) (kill : ∀ i, Kills (X i) (a*b))
    (ha : Scheme.{w} (fun i => LayerPacking.inside (U i) a) u q)
    (hb : Scheme.{w} (fun i => LayerPacking.inside (U i) b) u q) :
    Scheme.{w} U u q := by
  obtain ⟨I,Iu,Ic,Ie⟩ := ha
  obtain ⟨J,Ju,Jc,Je⟩ := hb
  let K := fun i => (I i).comap (projection (kill i)) ⊓ (J i).comap (projection (kill i).flip)
  refine ⟨K,?_,?_,?_⟩
  · intro i z hz
    have h₁ : b • z ∈ U i := Iu i hz.1
    have h₂ : a • z ∈ U i := Ju i hz.2
    exact (Submodule.Quotient.mk_eq_zero _).mp (common_zero co.symm
      ((qtest (U i)).mpr h₁) ((qtest (U i)).mpr h₂))
  · intro i
    refine (combine_vol _ _ (I i) (J i)).trans ((add_le_add (Ic i) (Jc i)).trans ?_)
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (torsion_size co (kill i) (U i)) (by unfold cost;positivity)
  intro W _ T hz r x hx
  exact common_zero (co.symm.pow (Fintype.card ι) (Fintype.card ι))
    (on_piece hz kill Ie r (fun i => (hx i).1))
    (on_piece hz (fun i => (kill i).flip) Je r (fun i => (hx i).2))

theorem split (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u) (n : ℕ) (hn : 0 < n) :
    ∀ {X : ι → Type v} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
      {U : ∀ i, Submodule ℤ (X i)},
      (∀ i, Kills (X i) n) → (∀ i, budget (U i) ≤ (2:ℝ)^(q i)*Real.log 2) →
      Scheme.{w} U u q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ U k c
    by_cases h : n = 1
    · subst n
      exact primary_scheme Nat.prime_two (fun i => primary_trivial (k i)) hu hk c
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨r,b,hb,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hr : r ≠ 0 := by
      intro e;apply hb;simpa [e,eq] using hd
    have h₁ : 0 < b := Nat.pos_of_ne_zero (fun h₀ => hn.ne' (by rw [eq,h₀,mul_zero]))
    have h₂ : b < n := by
      rw [eq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hr hp.one_lt) h₁
    have co := (hp.coprime_iff_not_dvd.mpr hb).pow_left r
    rw [eq] at k
    have h₃ (i : ι) : budget (LayerPacking.inside (U i) (p^r)) +
        budget (LayerPacking.inside (U i) b) ≤ (2:ℝ)^(q i)*Real.log 2 :=
      (torsion_size co (k i) (U i)).trans (c i)
    refine join co k (primary_scheme hp (fun i => primary_tors (X i) p r) hu hk ?_)
      (ih b h₂ h₁ (fun i => killed_tors (X i) b) ?_)
    · intro i
      exact (le_add_of_nonneg_right (positive _)).trans (h₃ i)
    intro i
    exact (le_add_of_nonneg_left (positive _)).trans (h₃ i)

end
end TwinFiltration.Tensor
