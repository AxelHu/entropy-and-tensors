import BilinearMoments.Escape

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve (cod)
open FactorialThreshold NullWindow

variable (P Q T : Submodule K X) [FiniteDimensional K X]

lemma two_extend (hp : cod (T ⊔ P)+r ≤ cod T) (hq : cod (T ⊔ Q)+r ≤ cod T)
    (n : ℕ) (hn : cod T = n+r) :
    ∃ H : Submodule K X, T ≤ H ∧ cod H = r ∧ H ⊔ P = ⊤ ∧ H ⊔ Q = ⊤ := by
  induction n generalizing T with
  | zero =>
    exact ⟨T,le_rfl,by omega,full_cod (by omega),full_cod (by omega)⟩
  | succ n ih =>
    have ht : T ≠ ⊤ := by
      intro he
      have ha := cod_add T
      rw [he,finrank_top] at ha
      rw [he] at hn
      omega
    obtain ⟨x,hx,hy⟩ := escape (obstacle_proper ht P) (obstacle_proper ht Q)
    have hh : r < cod T := by omega
    obtain ⟨H,hH,hH'⟩ := ih (axis T x) (escape_step hx hh hp) (escape_step hy hh hq)
      (by have := axis_dim (misses hx); omega)
    exact ⟨H,le_sup_left.trans hH,hH'⟩

variable {Y : Type} [AddCommGroup Y] [Module K Y]

/-- After killing a prescribed subspace, two large maps can still
be projected simultaneously onto the same space. -/
theorem both_onto (f : V →ₗ[K] X) (g : Y →ₗ[K] X)
    (hp : finrank K T + r ≤ finrank K f.range)
    (hq : finrank K T + r ≤ finrank K g.range) :
    ∃ H : Submodule K X, T ≤ H ∧ cod H = r ∧
      Surjective (H.mkQ.comp f) ∧ Surjective (H.mkQ.comp g) := by
  have hP : cod (T ⊔ f.range)+r ≤ cod T := by
    have := cod_antitone (show f.range ≤ T ⊔ f.range from le_sup_right)
    have := cod_add f.range
    have := cod_add T
    omega
  have hQ : cod (T ⊔ g.range)+r ≤ cod T := by
    have := cod_antitone (show g.range ≤ T ⊔ g.range from le_sup_right)
    have := cod_add g.range
    have := cod_add T
    omega
  obtain ⟨H,hH,hH',hf,hg⟩ := two_extend _ _ _ hP hQ (cod T-r) (by omega)
  exact ⟨H,hH,hH',by rwa [←LinearMap.range_eq_top,LinearMap.range_comp,Submodule.map_mkQ_eq_top],
    by rwa [←LinearMap.range_eq_top,LinearMap.range_comp,Submodule.map_mkQ_eq_top]⟩


end BilinearMoments
end
