import ExteriorEntropy.Project

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V]

lemma width_mono (ht : s ⊆ t) : width s ≤ width t :=
  cod_antitone (le_iInf fun _ => le_iInf fun hH => common_le (ht hH))

lemma uniform_link (ht : uniform t r) (he : ∀ H ∈ t, H ≤ S) :
    uniform (reduced S t) (r-cod S) := by
  intro B hB
  obtain ⟨H,hH,rfl⟩ := mem_image.mp hB
  have hd := cut_dim S H
  rw [sup_eq_left.mpr (he _ hH),ht H hH] at hd
  omega

/-- The combined width and rank bill of a downstream family and a family
realizing the link. Here g is measured downstairs, not for arbitrary lifts. -/
theorem witness_bill (s : Finset (Submodule K V)) (ht : uniform t r)
    (he : ∀ H ∈ t, H ≤ S) (k : ℕ) :
    ∃ g : ℕ, width (s ∪ t) ≤ width (reduced S s) + cod S + g ∧
      (r-cod S) * (volume (reduced S s) (k+2) +
                   cod S * volume (reduced S t) (k+1)) +
      g * (r-cod S).choose (k+2) ≤
        (r-cod S) * volume (s ∪ t) (k+2) := by
  let g := width (reduced S (s ∪ t)) - width (reduced S s)
  have hs : reduced S (s ∪ t) = reduced S s ∪ reduced S t := image_union ..
  have hg : width (reduced S (s ∪ t)) = width (reduced S s) + g := by
    exact (Nat.add_sub_of_le (width_mono (by rw [hs]; exact subset_union_left))).symm
  have h1 := width_cut (s ∪ t) S
  have h2 := cod_antitone (le_sup_left : S ≤ S ⊔ common (s ∪ t))
  refine ⟨g,by omega,?_⟩
  have h3 := mixed_wider (reduced S s) (uniform_link ht he) (k+1)
  rw [←hs,hg,add_mul] at h3
  have h4 := project_link he (subset_union_right (s₁ := s)) k
  nlinarith only [h3,Nat.mul_le_mul_left (r-cod S) h4]

theorem pivot_bill (hs : common s ≤ S) (ht : t ⊆ s)
    (he : ∀ H ∈ t, H ≤ S) (hls : l ⊆ s) (hall : common l = common s) (k : ℕ) :
    width s = width (reduced S l) + cod S ∧
    volume (reduced S l) (k+2) + cod S * volume (reduced S t) (k+1) ≤
      volume s (k+2) := by
  have h1 := width_cut l S
  rw [hall,sup_eq_left.mpr hs] at h1
  have hw : width l = width s := by rw [width,hall]; rfl
  rw [hw] at h1
  have h2 := Submodule.finrank_mono
    (bands_mono (image_subset_image hls : reduced S l ⊆ reduced S s) (k+2))
  exact ⟨h1.symm, (Nat.add_le_add_right h2 _).trans (project_link he ht k)⟩


end ExteriorEntropy
end
