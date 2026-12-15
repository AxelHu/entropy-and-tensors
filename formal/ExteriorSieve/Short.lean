import ExteriorSieve.Heavy

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {a n j : ℕ}

def select {J : Type} (K W : Type) [Field K] [AddCommGroup W] [Module K W] (e : J → ι) :
    (ι → W) →ₗ[K] (J → W) := LinearMap.pi fun i => LinearMap.proj (e i)

lemma select_onto {J : Type} {e : J → ι} (h : Injective e) :
    Surjective (select K W e) :=
  fun x => ⟨extend e x (fun _ => 0),funext (fun i => h.extend_apply x (fun _ => 0) i)⟩

lemma quotient_test [FiniteDimensional K V] (U : Submodule K V) (h : a ≤ cod U) :
    ∃ f : V →ₗ[K] (Fin a → K), Surjective f ∧ U ≤ f.ker := by
  let l := (finBasis K (V ⧸ U)).equivFun
  let e := Fin.castLE h
  let g := (select K K e).comp l.toLinearMap
  refine ⟨g.comp U.mkQ, ((select_onto (K := K) (W := K) (Fin.castLE_injective h)).comp l.surjective).comp
    U.mkQ_surjective, ?_⟩
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero U).mpr hx,map_zero]

def short (K : Type) [Field K] [Module K W] (j a : ℕ) (x : Fin n → ι → W) : Prop :=
  ∃ e : Fin j → ι, Injective e ∧
    ∃ f : (Fin j → W) →ₗ[K] (Fin a → K), Surjective f ∧
      ∀ i, f (select K W e (x i)) = 0

variable [Fintype ι] [FiniteDimensional K W] [Finite K] [Finite W]

lemma kernel_rows (g : (ι → W) →ₗ[K] (Fin a → K)) (hg : Surjective g) :
    Nat.card {x : Fin n → ι → W // ∀ i, g (x i) = 0} * Nat.card K^(a*n) ≤
      Nat.card (Fin n → ι → W) := by
  let f : {x : Fin n → ι → W // ∀ i, g (x i) = 0} → (Fin n → g.ker) :=
    fun x i => ⟨x.val i,x.property i⟩
  have inj : Injective f := fun x y e => Subtype.ext <|
    funext fun i => congrArg (fun t : g.ker => t.val) (congrFun e i)
  apply (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective _ inj)).trans
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, pow_mul, ←mul_pow]
  apply Nat.pow_le_pow_left
  apply subspace_card
  have eq := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg,finrank_top,finrank_pi,Fintype.card_fin,add_comm] at eq
  exact le_of_eq eq

lemma short_bound {u g : ℕ} (ht : Nat.card ι ≤ Nat.card K^u)
    (hg : g + (u*j + j*finrank K W*a) ≤ a*n) :
    Nat.card {x : Fin n → ι → W // short K j a x} * Nat.card K^g ≤
      Nat.card (Fin n → ι → W) := by
  let I := {e : Fin j → ι // Injective e} ×
    {f : (Fin j → W) →ₗ[K] Fin a → K // Surjective f}
  let Q := fun i : I => i.2.val.comp (select K W i.1.val)
  have le : Nat.card I ≤ Nat.card K^(u*j + j*finrank K W*a) := by
    have lt₁ : Nat.card {e : Fin j → ι // Injective e} ≤ Nat.card (Fin j → ι) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have lt₂ : Nat.card {f : (Fin j → W) →ₗ[K] Fin a → K // Surjective f} ≤
        Nat.card ((Fin j → W) →ₗ[K] Fin a → K) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [Nat.card_fun,Nat.card_fin] at lt₁
    rw [count_maps,finrank_pi_fintype,finrank_pi,Fintype.card_fin,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul] at lt₂
    rw [Nat.card_prod,pow_add,pow_mul (Nat.card K) u]
    exact Nat.mul_le_mul (lt₁.trans (Nat.pow_le_pow_left ht _)) lt₂
  have cov (x : Fin n → ι → W) (hx : short K j a x) : ∃ i, ∀ l, Q i (x l) = 0 := by
    obtain ⟨e,he,f,hf,ez⟩ := hx
    exact ⟨(⟨e,he⟩,⟨f,hf⟩),ez⟩
  apply remove_cost Nat.card_pos _ hg
  have out := scaled_union (short K j a) (fun i x => ∀ l, Q i (x l) = 0)
    (pow_pos Nat.card_pos (a*n)) cov
    (fun i => kernel_rows (Q i) (i.2.property.comp (select_onto i.1.property)))
  rw [mul_comm (Nat.card (Fin n → ι → W))]
  exact out.trans (Nat.mul_le_mul_right _ le)

end ExteriorSieve
end
