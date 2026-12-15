import NullWindow.Dense

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {u b : ℕ} {A H S : Submodule K V} {B : Submodule K S}

lemma fibre_projection (hs : H ⊔ S = ⊤) (hc : cut S H = B) :
    ∃ P : V →ₗ[K] (S ⧸ B), P.ker = H ∧ ∀ x : S, P x = B.mkQ x := by
  have hex : ∀ x : V, ∃ z : S, x - z.val ∈ H := by
    intro x
    have h : x ∈ H ⊔ S := by rw [hs];trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨⟨z,hz⟩,by simpa using hy⟩
  choose f hf using hex
  have he (x : V) (z : S) (h : x - z.val ∈ H) : B.mkQ (f x) = B.mkQ z := by
    rw [←sub_eq_zero,←map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,←hc]
    change (f x).val - z.val ∈ H
    simpa using H.sub_mem h (hf x)
  let P : V →ₗ[K] (S ⧸ B) := {
    toFun := fun x => B.mkQ (f x)
    map_add' := by
      intro x y
      rw [←map_add]
      apply he
      change x + y - ((f x).val + (f y).val) ∈ H
      rw [add_sub_add_comm]
      exact H.add_mem (hf _) (hf _)
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply]
      rw [←map_smul]
      apply he
      change c • x - c • (f x).val ∈ H
      rw [←smul_sub]
      exact H.smul_mem c (hf _)
  }
  refine ⟨P,?_,fun x => he x x (by simp)⟩
  ext x
  change B.mkQ (f x) = 0 ↔ x ∈ H
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,←hc]
  change (f x).val ∈ H ↔ x ∈ H
  constructor
  · intro h;simpa using H.add_mem (hf x) h
  · intro h;simpa using H.sub_mem h (hf x)

variable [FiniteDimensional K V] [Finite K]
  {t : Finset (Submodule K V)}

/-- In a dense fibre, one additional lift above the chosen representative
forces the mixed reserve, regardless of the other witnesses used. -/
theorem dense_pair (ha : cod A = r) (hs : cod S = u) (hB : cod B = r)
    (hAS : A ≤ S) (hH : H ∈ t) (hT : ∀ U ∈ t, U ⊔ S = ⊤)
    (ht : ∀ U ∈ t, cut S U = B) (hb : b ≤ r-u)
    (hbig : Nat.card K ^ ((r-u-b)*b+b+u*(b+u)) < t.card) :
    ∃ H' ∈ t, ∀ s : Finset (Submodule K V), (∀ U ∈ s, U ⊔ S = ⊤) →
      H ∈ s → H' ∈ s → ∀ h : ℕ,
      volume (reduced S s) (h+2) + r.choose (h+2) + u*b*(r-u-b).choose h ≤
      volume (insert A s) (h+2) + (meetRank S A s).choose (h+2) := by
  choose Q hQ he using fun i : t => fibre_projection (hT i i.property) (ht i i.property)
  let a : t := ⟨H,hH⟩
  have hi : Injective Q := by
    intro x y e
    apply Subtype.ext
    exact (hQ x).symm.trans ((congrArg LinearMap.ker e).trans (hQ y))
  have hon : ∀ y, ∃ x ∈ S, Q a x = y := by
    intro y
    obtain ⟨x,rfl⟩ := B.mkQ_surjective y
    exact ⟨x,x.property,he a x⟩
  have hpq : ∀ i x, x ∈ S → Q a x = Q i x :=
    fun i x hx => (he a ⟨x,hx⟩).trans (he i ⟨x,hx⟩).symm
  have hv : finrank K (S ⧸ B) = r := hB
  obtain ⟨i,hh⟩ := dense_graph hv ha hs hAS hon hb hi hpq (by simpa using hbig)
  refine ⟨i,i.property,?_⟩
  rw [hQ a,hQ i] at hh
  exact hh


end NullWindow
end
