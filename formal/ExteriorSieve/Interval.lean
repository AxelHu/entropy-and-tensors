import ExteriorSieve.Automorphisms

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {d r : ℕ} {I : Type} [Finite K] [FiniteDimensional K V]

lemma kernel_bound {A : Submodule K V} (P : I → Submodule K V) (inj : Injective P)
    (sub : ∀ i, A ≤ P i) (dim : ∀ i, cod (P i) = d) :
    Nat.card I * Nat.card K ^ (d*d) ≤ Nat.card K ^ (cod A*d+d) := by
  let B := Fin d → K
  have hb : finrank K B = d := by unfold B;rw [finrank_pi,Fintype.card_fin]
  let e (i : I) := LinearEquiv.ofFinrankEq (V ⧸ P i) B (R := K) ((dim i).trans hb.symm)
  let f (i : I) (a : B ≃ₗ[K] B) := a.toLinearMap.comp
      ((e i).toLinearMap.comp (P i).mkQ)
  have rule (i a) : (f i a).ker = P i := by
    simp only [f,LinearEquiv.ker_comp,Submodule.ker_mkQ]
  let code : I × (B ≃ₗ[K] B) → {g : V →ₗ[K] B // A ≤ g.ker} :=
    fun u => ⟨f u.1 u.2,by rw [rule];exact sub _⟩
  have hi : Injective code := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have eq : f x a = f y b := congrArg Subtype.val h
    have : x = y := inj (by rw [←rule x a,←rule y b,eq])
    subst y
    congr 1
    apply LinearEquiv.ext
    intro z
    obtain ⟨w,rfl⟩ := ((e x).surjective.comp (P x).mkQ_surjective) z
    exact DFunLike.congr_fun eq w
  haveI : Finite (V →ₗ[K] B) := Module.finite_of_finite K
  haveI : Finite (B ≃ₗ[K] B) := Finite.of_injective
    (fun f : B ≃ₗ[K] B => (f : B → B)) DFunLike.coe_injective
  have a := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod] at a
  have u : Nat.card I * Nat.card (B ≃ₗ[K] B) ≤ Nat.card K ^ (cod A*d) := by
    have ah := count_zero (W := B) A
    rw [hb] at ah
    exact a.trans ah.le
  have h := aut_size (W := B) (K := K)
  rw [hb] at h
  apply (Nat.mul_le_mul_left (Nat.card I) h).trans
  rw [←mul_assoc,pow_add]
  exact Nat.mul_le_mul_right _ u

omit [Finite K] in
lemma cod_restrict {A Z : Submodule K V} (h : A ≤ Z) :
    cod (A.comap Z.subtype) + cod Z = cod A := by
  have eq : finrank K (A.comap Z.subtype) = finrank K A := by
    rw [←Z.finrank_map_subtype_eq,Submodule.map_comap_subtype,inf_eq_right.mpr h]
  have := (A.comap Z.subtype).finrank_quotient_add_finrank
  have := Z.finrank_quotient_add_finrank
  have := A.finrank_quotient_add_finrank
  unfold cod
  omega

lemma subspace_bound {Z : Submodule K V} (P : I → Submodule K V)
    (inj : Injective P) (sub : ∀ i, P i ≤ Z)
    (dim : ∀ i, cod (P i) = d + cod Z) :
    Nat.card I * Nat.card K ^ (d*d) ≤ Nat.card K ^ (finrank K Z*d+d) := by
  have eq (i) : ((P i).comap Z.subtype).map Z.subtype = P i := by
    rw [Submodule.map_comap_subtype,inf_eq_right.mpr (sub i)]
  have hi : Injective (fun i => (P i).comap Z.subtype) := by
    intro x y h
    apply inj
    dsimp at h
    rw [←eq x,←eq y,h]
  have hc : ∀ i, cod ((P i).comap Z.subtype) = d :=
    fun i => Nat.add_right_cancel ((cod_restrict (sub i)).trans (dim i))
  have z := kernel_bound (A := ⊥) _ hi (fun _ => bot_le) hc
  have d' : cod (⊥ : Submodule K Z) = finrank K Z := by
    simpa [cod] using (⊥ : Submodule K Z).finrank_quotient_add_finrank
  rwa [d'] at z

end ExteriorSieve
end
