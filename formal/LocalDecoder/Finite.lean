import TwinFiltration.Coprime

/-! An arbitrary set of inputs, with repetition permitted in a tuple.
Adapt the primary gluing of TwinFiltration to this quantifier order. -/
namespace LocalDecoder.Policy
open LayerPacking Submodule Function
open TwinFiltration TwinFiltration.Tensor
open SlidingPencil MixedSubstitution
open LayerCriterion BiasCompression
noncomputable section
universe w j v z
variable {S : Type z} {X : S → Type v} [∀ i, AddCommGroup (X i)]
  {p u n : ℕ} {U : ∀ i, Submodule ℤ (X i)}
  {q : S → ℕ} {c : S → ℝ}

def Works (U K : ∀ i, Submodule ℤ (X i)) (u : ℕ) : Prop :=
  ∀ {ι : Type j} [Fintype ι] (f : ι → S), Fintype.card ι ≤ 2*u →
    Uniform.{w} (X:=fun i => X (f i)) (fun i => U (f i)) (fun i => K (f i))

def FinitePlan (U : ∀ i, Submodule ℤ (X i)) (u : ℕ) (q : S → ℕ) : Prop :=
  ∃ K, (∀ i, K i ≤ U i) ∧ (∀ i, budget (K i) ≤ cost u (q i) * budget (U i)) ∧
    Works.{w,j} U K u

lemma primary_plan [∀ i, Finite (X i)] (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (hu : 0 < u)
    (c : ∀ i, budget (U i) ≤ (2:ℝ)^(q i)*Real.log 2) : FinitePlan.{w,j} U u q := by
  have hg : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have h (i : S) : cod p (U i) ≤ (2:ℝ)^q i :=
    (div_le_iff₀ (lg_pos hp)).mpr ((c i).trans (mul_le_mul_of_nonneg_left hg (by positivity)))
  choose K hK cK using fun i => channel hp (hX i) hu (U i) (h i)
  refine ⟨K,fun i => (hK i).1,?_,?_⟩
  · intro i
    have b := cK i
    rw [cod,cod,←mul_div_assoc] at b
    exact (div_le_div_iff_of_pos_right (lg_pos hp)).mp b
  intro ι _ f hk W _ T hz a z hx
  have b := universal_layers hp (fun i => hX (f i)) hz hu hk (fun i => hK (f i)) (a:ℤ) z (fun i => by
    rw [natCast_zsmul];exact (qtest _).mpr (hx i))
  rwa [natCast_zsmul] at b

variable {a b : ℕ}

lemma stitch [∀ i, Finite (X i)] (co : a.Coprime b) (kill : ∀ i, Kills (X i) (a*b))
    (ha : FinitePlan.{w,j} (fun i => LayerPacking.inside (U i) a) u q)
    (hb : FinitePlan.{w,j} (fun i => LayerPacking.inside (U i) b) u q) :
    FinitePlan.{w,j} U u q := by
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
  intro ι _ f hk W _ T hz r x hx
  exact common_zero (co.symm.pow (Fintype.card ι) (Fintype.card ι))
    (on_piece hz (fun i => kill (f i)) (Ie f hk) r (fun i => (hx i).1))
    (on_piece hz (fun i => (kill (f i)).flip) (Je f hk) r (fun i => (hx i).2))

theorem simultaneous (hu : 0 < u) (n : ℕ) (hn : 0 < n) :
    ∀ {X : S → Type v} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
      {U : ∀ i, Submodule ℤ (X i)},
      (∀ i, Kills (X i) n) → (∀ i, budget (U i) ≤ (2:ℝ)^(q i)*Real.log 2) →
      FinitePlan.{w,j} U u q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ U k c
    by_cases h : n = 1
    · subst n
      exact primary_plan Nat.prime_two (fun i => primary_trivial (k i)) hu c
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
    have h₃ (i : S) : budget (LayerPacking.inside (U i) (p^r)) +
        budget (LayerPacking.inside (U i) b) ≤ (2:ℝ)^(q i)*Real.log 2 :=
      (torsion_size co (k i) (U i)).trans (c i)
    refine stitch co k (primary_plan hp (fun i => primary_tors (X i) p r) hu ?_)
      (ih b h₂ h₁ (fun i => killed_tors (X i) b) ?_)
    · intro i
      exact (le_add_of_nonneg_right (positive _)).trans (h₃ i)
    intro i
    exact (le_add_of_nonneg_left (positive _)).trans (h₃ i)

end
end LocalDecoder.Policy
