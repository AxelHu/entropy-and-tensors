import ExteriorSieve.Strips

noncomputable section
namespace FactorialThreshold
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
lemma image_cost (f : V →ₗ[K] W) (P : Submodule K V) :
    finrank K (P.map f) + finrank K ↥(P ⊓ f.ker) = finrank K P := by
  have h := (f.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

lemma quotient_cost (U P : Submodule K V) :
    finrank K ↥(U ⊔ P) = finrank K U + finrank K (P.map U.mkQ) := by
  have h := image_cost U.mkQ P
  rw [Submodule.ker_mkQ, inf_comm] at h
  have h' := U.finrank_sup_add_finrank_inf_eq P
  omega

def lower (M N : V →ₗ[K] W) : M.ker →ₗ[K] W ⧸ M.range :=
  M.range.mkQ.comp (N.comp M.ker.subtype)

lemma drop (M N : V →ₗ[K] W) :
    finrank K M.range + 2 * finrank K (lower M N).range ≤
      finrank K (M+N).range + finrank K N.range := by
  have hi : M.ker.map N ≤ (M+N).range ⊓ N.range := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x, by simp [LinearMap.mem_ker.mp hx]⟩, x, rfl⟩
  have hs : M.range ⊔ M.ker.map N ≤ (M+N).range ⊔ N.range := by
    refine sup_le ?_ (le_sup_of_le_right (hi.trans inf_le_right))
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨x,rfl⟩, _, ⟨-x,rfl⟩, by simp⟩
  have h := Submodule.finrank_mono hs
  rw [quotient_cost M.range] at h
  have h' := Submodule.finrank_mono hi
  have h'' := Submodule.finrank_map_le M.range.mkQ (M.ker.map N)
  have h₀ := (M+N).range.finrank_sup_add_finrank_inf_eq N.range
  unfold lower
  rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  omega

/-- Any additive family of matrices with rank at most s fits in the
union of at most 2s rows and 2s columns, after changes of bases. -/
theorem compression {ι : Type} [Add ι] (L : ι → V →ₗ[K] W) {s : ℕ}
    (hadd : ∀ i j, L (i+j) = L i + L j)
    (hb : ∀ i, finrank K (L i).range ≤ s) :
    ∃ (X : Submodule K V) (Y : Submodule K W),
      finrank K V ≤ finrank K X + 2*s ∧ finrank K Y ≤ 2*s ∧
      ∀ i x, x ∈ X → L i x ∈ Y := by
  induction s using Nat.strong_induction_on generalizing V W with
  | h s ih =>
    by_cases hs : s = 0
    · subst s
      refine ⟨⊤, ⊥, by simp, by simp, fun i x _ => ?_⟩
      have hz : (L i).range = ⊥ := Submodule.finrank_eq_zero.mp (by have := hb i; omega)
      rw [LinearMap.range_eq_bot.mp hz]
      simp
    by_cases hm : ∃ j, finrank K (L j).range = s
    · obtain ⟨j,hj⟩ := hm
      have hr : ∀ i, finrank K (lower (L j) (L i)).range ≤ s/2 := by
        intro i
        have h := drop (L j) (L i)
        rw [hj, ← hadd] at h
        have := hb i
        have := hb (j+i)
        omega
      have ha : ∀ i k, lower (L j) (L (i+k)) = lower (L j) (L i) + lower (L j) (L k) := by
        intro i k
        rw [hadd]
        ext x
        simp [lower]
      obtain ⟨X,Y,hX,hY,h⟩ := ih (s/2) (by omega) (fun i => lower (L j) (L i)) ha hr
      refine ⟨X.map (L j).ker.subtype, Y.comap (L j).range.mkQ, ?_, ?_, ?_⟩
      · rw [Submodule.finrank_map_subtype_eq]
        have := (L j).finrank_range_add_finrank_ker
        omega
      · have h' := image_cost (L j).range.mkQ (Y.comap (L j).range.mkQ)
        rw [Submodule.ker_mkQ] at h'
        have h₁ := Submodule.finrank_mono
          (Submodule.map_comap_le (L j).range.mkQ Y)
        have h₂ := Submodule.finrank_mono
          (inf_le_right : Y.comap (L j).range.mkQ ⊓ (L j).range ≤ (L j).range)
        omega
      · rintro i _ ⟨x,hx,rfl⟩
        exact h i x hx
    · push Not at hm
      obtain ⟨X,Y,hX,hY,h⟩ := ih (s-1) (by omega) L hadd
        (fun i => by have := hb i; have := hm i; omega)
      exact ⟨X,Y,by omega,by omega,h⟩


end FactorialThreshold
end
