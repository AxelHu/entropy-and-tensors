import NullWindow.DisjointRank

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable [FiniteDimensional K V] [FiniteDimensional K W] [Finite K]
  {u b : ℕ} {E : Submodule K W} {A S : Submodule K V} {P : V →ₗ[K] W}
  {I : Type} {Q : I → V →ₗ[K] W}

/-- Rank cost of a lifted graph family with one common restriction. -/
theorem thin (hv : finrank K W = r) (hs : cod S = u) (he : finrank K E = u)
    (hb : b ≤ r-u) (hi : Injective Q) (hpq : ∀ i x, x ∈ S → P x = Q i x)
    (hsmall : ∀ i, finrank K (((P - Q i).range).map E.mkQ) ≤ b) :
    Nat.card I ≤ Nat.card K ^ ((r-u-b)*b+b+u*(b+u)) := by
  have hv' : finrank K (W ⧸ E) = r-u := by
    have := E.finrank_quotient_add_finrank
    omega
  let J := Planes K (W ⧸ E) b
  haveI : Finite (W ⧸ E) := Module.finite_of_finite K
  haveI : Finite (Submodule K (W ⧸ E)) := Finite.of_injective _ (SetLike.coe_injective :
    Injective (SetLike.coe : Submodule K (W ⧸ E) → Set (W ⧸ E)))
  have hJ : Nat.card J ≤ Nat.card K ^ ((r-u-b)*b+b) := by
    have h := upper_spaces (I := J) Subtype.val ⊤ Subtype.val_injective
      (fun _ => le_top) (fun j => j.property) (by rw [finrank_top,hv']; exact hb)
    rwa [finrank_top,hv'] at h
  let D (j : J) := j.val.comap E.mkQ
  let T (j : J) := {f : V →ₗ[K] (D j) // S ≤ f.ker}
  haveI (j : J) : Finite (V →ₗ[K] D j) := Module.finite_of_finite K
  have hT : ∀ j, Nat.card (T j) ≤ Nat.card K ^ (u*(b+u)) := by
    intro j
    change vanishing (D j) S ≤ _
    unfold D
    rw [count_zero,preimage_dim,he,hs,j.property]
  have hw : ∀ i, ∃ j, (P - Q i).range ≤ D j := by
    intro i
    obtain ⟨B,hB,hb⟩ := extend_subspace _ (hsmall i) (hv'.symm ▸ hb)
    exact ⟨⟨B,hb⟩,Submodule.map_le_iff_le_comap.mp hB⟩
  choose j hj using hw
  let f i := (P - Q i).codRestrict (D (j i)) fun x => hj i (LinearMap.mem_range_self _ _)
  have hf (i : I) : S ≤ (f i).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact sub_eq_zero.mpr (hpq i x hx)
  let encode (i : I) : (j : J) × T j := ⟨j i,f i,hf i⟩
  let decode (z : (j : J) × T j) := (D z.1).subtype.comp z.2.val
  have hinj : Injective encode := by
    intro i i' h
    have h' : P - Q i = P - Q i' := congrArg decode h
    exact hi (sub_right_injective h')
  refine (Nat.card_le_card_of_injective _ hinj).trans ?_
  rw [pow_add _ _ (u*(b+u))]
  exact (card_fibres T _ hT).trans (Nat.mul_le_mul_right _ hJ)

theorem dense_graph (hv : finrank K W = r) (ha : cod A = r) (hs : cod S = u)
    (hAS : A ≤ S) (hon : ∀ y, ∃ x ∈ S, P x = y)
    (hb : b ≤ r-u) (hi : Injective Q) (hpq : ∀ i x, x ∈ S → P x = Q i x)
    (hbig : Nat.card K ^ ((r-u-b)*b+b+u*(b+u)) < Nat.card I) :
    ∃ i, ∀ s : Finset (Submodule K V), (∀ U ∈ s, U ⊔ S = ⊤) →
      P.ker ∈ s → (Q i).ker ∈ s → ∀ h : ℕ,
      volume (reduced S s) (h+2) + r.choose (h+2) + u*b*(r-u-b).choose h ≤
      volume (insert A s) (h+2) + (meetRank S A s).choose (h+2) := by
  obtain ⟨E,hE,he⟩ := fixed_axis hv ha hs hAS hon
  obtain ⟨i,hbi⟩ : ∃ i, b ≤ finrank K (((P - Q i).range).map E.mkQ) := by
    by_contra! h
    exact hbig.not_ge (thin hv hs he hb hi hpq fun i => (h i).le)
  obtain ⟨F,hF,hdis,hf⟩ := disjoint_rank _ _ hbi
  have hc : cod (E ⊔ F) = r-u-b := by
    have h1 := E.finrank_sup_add_finrank_inf_eq F
    rw [hdis.eq_bot,finrank_bot] at h1
    have := cod_add (E ⊔ F)
    omega
  refine ⟨i,?_⟩
  intro s hU hP hQ h
  have hh := graph_price hU ha hAS hP hQ (hpq i) hon hE hF hdis h
  rwa [he,hf,hc] at hh


end NullWindow
end
