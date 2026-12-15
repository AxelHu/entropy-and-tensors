import BilinearExplosion.NestedDetect

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open BilinearMoments

variable (L : ι → Dual K X) (n : ι → ℕ) (N : ℕ)

def cut (j : Fin N) : X →ₗ[K] (ι → K) :=
  LinearMap.pi fun i => if j.val < n i then L i else 0

variable {N}

lemma seen_iff (u : V →ₗ[K] X) (f : Fin N → V) :
    missed (cut L n N) u f ↔ ∀ i, ∀ j : Fin N, j.val < n i → L i (u (f j)) = 0 := by
  constructor
  · intro h i j hj
    have he := congrFun (h j) i
    simpa [cut,hj] using he
  intro h j
  funext i
  by_cases hi : j.val < n i
  · simpa [cut,hi] using h i j hi
  simp [cut,hi]

def columnSpan (f : Fin N → V) (i : ι) :=
  Submodule.span K (f '' {j : Fin N | j.val < n i})

lemma col_mem {j : Fin N} {i : ι} (f : Fin N → V) (hj : j.val < n i) :
    f j ∈ columnSpan (K := K) n f i :=
  Submodule.subset_span ⟨_,hj,rfl⟩

lemma col_dim (i : ι) (f : Fin N → V) :
    finrank K (columnSpan (K := K) n f i) ≤ n i := by
  let S := (univ : Finset (Fin N)).filter (fun j => j.val < n i)
  have h : #S ≤ n i := by
    rcases le_total (n i) N with h|h
    · exact (prefix_card h).le
    exact (card_le_univ _).trans ((Fintype.card_fin N).le.trans h)
  have he : columnSpan (K := K) n f i = Submodule.span K (↑(S.image f) : Set V) := by
    simp [columnSpan,S]
  rw [he]
  exact (finrank_span_finset_le_card _).trans (card_image_le.trans h)

def ReadRows (A : Submodule K (V →ₗ[K] X)) (f : Fin N → V) :=
  ∀ u ∈ A, (∀ i, ∀ j : Fin N, j.val < n i → L i (u (f j)) = 0) → u = 0

theorem read_rows [Finite K] [FiniteDimensional K V] [FiniteDimensional K X]
    (A : Submodule K (V →ₗ[K] X))
    (h : ∀ P : Submodule K X, P ≠ ⊥ →
      finrank K (slice A P) + ((finrank K X)^2 + 1) ≤ toll (cut L n N) P) :
    ∃ f : Fin N → V, ReadRows L n A f := by
  obtain ⟨f,hf⟩ := nested_detect _ A h
  exact ⟨f,fun u hu hm => hf u hu ((seen_iff _ _ _ _).mpr hm)⟩


end BilinearExplosion
end
