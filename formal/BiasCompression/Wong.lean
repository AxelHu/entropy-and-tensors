import BiasCompression.Length

/-! The minimal closed submodule of a pencil. The key point is
that the *same* submodule is contained in the range of every member.
The proof uses neither matrix determinants nor basis choices. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable (U : Submodule R M) (L : Submodule R N) (D A : M →ₗ[R] N)

def cut (U : Submodule R M) (L : Submodule R N) (D : M →ₗ[R] N) :=
  U ⊓ L.comap D

def grow (U : Submodule R M) (L : Submodule R N) (D : M →ₗ[R] N) :=
  L ⊔ U.map D

def stable := sInf {H : Submodule R N | L ≤ H ∧ (cut U H D).map A ≤ H}

lemma stable_start : L ≤ stable U L D A :=
  le_sInf fun _ h => h.1

lemma stable_step : (cut U (stable U L D A) D).map A ≤ stable U L D A := by
  apply le_sInf
  intro H h
  apply le_trans _ h.2
  exact Submodule.map_mono (inf_le_inf_left _ (Submodule.comap_mono (sInf_le h)))

lemma stable_le {H : Submodule R N} (l : L ≤ H) (h : (cut U H D).map A ≤ H) :
    stable U L D A ≤ H := sInf_le ⟨l,h⟩

lemma stable_hit (s : R) : stable U L D A ≤ grow U L (A + s • D) := by
  apply stable_le U L D A le_sup_left
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  have ex : (A+s • D) x ∈ grow U L (A + s • D) :=
    (show U.map (A+s • D) ≤ grow U L (A+s • D) from le_sup_right) ⟨x,hx.1,rfl⟩
  change A x + s • D x ∈ grow U L (A + s • D) at ex
  simpa using (grow U L (A + s • D)).sub_mem ex
    ((grow U L (A + s • D)).smul_mem s (show D x ∈ grow U L (A+s • D) from hx.2))

lemma stable_next :
    grow (cut U L D) (grow U L D) A ≤ grow U L D ⊔ stable U L D A := by
  apply sup_le le_sup_left
  apply le_trans _ le_sup_right
  apply le_trans _ (stable_step U L D A)
  exact Submodule.map_mono (inf_le_inf_left _ (Submodule.comap_mono (stable_start U L D A)))

lemma stable_cut {H : Submodule R N} (st : (cut U H D).map A ≤ H) (s : R) :
    cut U H D ≤ cut U H (A+s • D) := by
  intro x hx
  exact ⟨hx.1,H.add_mem (st ⟨x,hx,rfl⟩) (H.smul_mem s hx.2)⟩

end
end BiasCompression
