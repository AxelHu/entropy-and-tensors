import BilinearMoments.Cross

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve FactorialThreshold

variable [Fintype ι] (S : V →ₗ[K] (ι → X)) (i : ι)
variable {Y Z : Type} [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
variable (C : Stack K X ι →ₗ[K] (Y → Z → K))
variable (f : Y →ₗ[K] X) (g : Z →ₗ[K] X)
variable [FiniteDimensional K X] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem extra_cost (hc : Visible i C f g)
    (hf : finrank K (roof S) + r ≤ finrank K f.range)
    (hg : finrank K (roof S) + r ≤ finrank K g.range) :
    r.choose 2 ≤ finrank K ((rows S).ker.map C) := by
  obtain ⟨H,hH,hd,h₁,h₂⟩ := both_onto (roof S) f g hf hg
  have hi := LinearMap.finrank_range_of_inj (visible_inj i C f g hc H h₁ h₂)
  unfold cod at hd
  rw [rank_alt,hd,LinearMap.range_comp] at hi
  rw [←hi]
  exact Submodule.finrank_mono (Submodule.map_mono (no_rows S i H hH))

theorem joint_cost (hs : Injective S) (hc : Visible i C f g)
    (hf : Fintype.card ι * finrank K V + r ≤ finrank K f.range)
    (hg : Fintype.card ι * finrank K V + r ≤ finrank K g.range)
    (B : Submodule K (Stack K X ι)) (hb : B ≤ (rows S).ker) (hc' : B ≤ C.ker) :
    finrank K B + finrank K V * (finrank K X - Fintype.card ι * finrank K V) + r.choose 2 ≤
      Fintype.card ι * (finrank K X).choose 2 := by
  have he := span_cost S
  have hw := row_rank S hs
  have hA := cod_add (roof S)
  have hu := Nat.mul_le_mul_left (finrank K V)
    (show finrank K X - Fintype.card ι * finrank K V ≤ cod (roof S) by omega)
  have hv := extra_cost S i C f g (r:=r) hc (by omega) (by omega)
  have hB := Submodule.finrank_mono (le_inf hb hc')
  have hC := image_cost C (rows S).ker
  have hD := (rows S).finrank_range_add_finrank_ker
  have hE : finrank K (Stack K X ι) = Fintype.card ι * (finrank K X).choose 2 := by
    unfold Stack
    rw [finrank_pi_fintype]
    simp [rank_alt]
  omega


end BilinearMoments
end
