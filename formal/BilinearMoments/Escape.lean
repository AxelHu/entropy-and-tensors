import NullWindow.Spaces

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve (cod)
open FactorialThreshold NullWindow

variable {P Q T : Submodule K X}

lemma escape (hp : P ≠ ⊤) (hq : Q ≠ ⊤) : ∃ x, x ∉ P ∧ x ∉ Q := by
  have ha {L : Submodule K X} (hl : L ≠ ⊤) : ∃ x, x ∉ L := by
    by_contra! h
    exact hl (top_unique fun x _ => h x)
  obtain ⟨x,hx⟩ := ha hp
  obtain ⟨y,hy⟩ := ha hq
  by_cases h₁ : x ∈ Q
  · by_cases h₂ : y ∈ P
    · refine ⟨x+y,fun he => hx ?_,fun he => hy ?_⟩
      · simpa using P.sub_mem he h₂
      · simpa using Q.sub_mem he h₁
    exact ⟨y,h₂,hy⟩
  exact ⟨x,hx,h₁⟩

def obstacle (T P : Submodule K X) := if T ⊔ P = ⊤ then T else T ⊔ P

lemma obstacle_proper (h : T ≠ ⊤) (P : Submodule K X) : obstacle T P ≠ ⊤ := by
  unfold obstacle
  split <;> assumption

lemma misses {x : X} (h : x ∉ obstacle T P) : x ∉ T := by
  unfold obstacle at h
  split at h
  · exact h
  · exact fun hx => h ((show T ≤ T ⊔ P from le_sup_left) hx)

variable [FiniteDimensional K X]

lemma escape_step {x : X} (hx : x ∉ obstacle T P) (ht : r < cod T)
    (hp : cod (T ⊔ P) + r ≤ cod T) :
    cod (axis T x ⊔ P) + r ≤ cod (axis T x) := by
  have he := axis_dim (misses hx)
  have h₀ : axis T x ⊔ P = axis (T ⊔ P) x := by
    rw [axis,axis,sup_right_comm]
  by_cases hh : T ⊔ P = ⊤
  · rw [h₀,hh,axis,top_sup_eq]
    have hh' := cod_add (⊤ : Submodule K X)
    rw [finrank_top] at hh'
    omega
  rw [obstacle,if_neg hh] at hx
  have hd := axis_dim hx
  rw [h₀]
  omega

lemma full_cod (h : cod P = 0) : P = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_eq le_top
  have := cod_add P
  rw [finrank_top]
  omega


end BilinearMoments
end
