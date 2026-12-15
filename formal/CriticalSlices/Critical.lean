import CriticalSlices.Canonical

/-! The principal ideal of critical directions. No invariance assumption on tested subspaces. -/

noncomputable section
namespace FixedSlices
open SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module MeasureTheory

theorem critical_slices
    {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (r : A → ℝ) (U : A → E ≃ₗᵢ[ℝ] E) (b : A → E)
    (hr : ∀ a, 0 < r a) (hc : ∀ a, r a < 1)
    (hf : ∀ (z : E) (V : Submodule ℝ E),
      (∀ a x, x-z ∈ V → b a + r a • U a x - z ∈ V) → V = ⊤)
    (X : Set E) (hk : IsCompact X) (hn : X.Nonempty)
    (hx : X = ⋃ a, (fun x => b a + r a • U a x) '' X)
    (s : ℝ) (ht : ∑ a, r a ^ s = 1)
    (hdrop : dimH X < min (finrank ℝ E : ENNReal) (ENNReal.ofReal s))
    (hfree : ∀ n : ℕ, Function.Injective (fun w : Fin n → A =>
      fun x : E => (List.ofFn w).foldr (fun a y => b a + r a • U a y) x)) :
    ∃ V : Submodule ℝ E, 0 < finrank ℝ V ∧ finrank ℝ V < finrank ℝ E ∧
      (∀ a x, x ∈ V → U a x ∈ V) ∧
      let J := fun Y : Set E => ∃ Z : ℕ → Set E,
        (∀ i, dimH (Z i) < dimH X) ∧ X ⊆ Y ∪ ⋃ i, Z i
      let G := {x ∈ X | dimH {z ∈ X | z-x ∈ V} = finrank ℝ V}
      (∃ ε : ℝ, 0 < ε ∧ ∀ W : Submodule ℝ E, ¬ W ≤ V → ∀ Y, J Y →
          dimH X + ENNReal.ofReal ε ≤ dimH (Wᗮ.starProjection '' Y) + finrank ℝ W) ∧
      (∃ Y ⊆ X, J Y ∧ G ⊆ Y ∧ dimH Y = dimH X ∧
        ∀ W ≤ V, dimH (Wᗮ.starProjection '' Y) + finrank ℝ W = dimH X) ∧
      (∃ F ⊆ G, IsCompact F ∧ dimH F = dimH X ∧
        (dimH (Vᗮ.starProjection '' F) + finrank ℝ V = dimH X) ∧
        ∀ x ∈ F, dimH {z ∈ F | z-x ∈ V} = finrank ℝ V) := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let p (a : A) := r a ^ s
  have hp (a : A) : 0 < p a := Real.rpow_pos_of_pos (hr _) _
  let D : SIFS A E := ⟨⟨p,fun a => (hp a).le,ht⟩,hp,r,U,b,hr,hc⟩
  have hh : X = ⋃ a, D.letter a '' X := hx
  have he' := hdrop.trans_le (min_le_left _ _)
  have hn' : 0 < finrank ℝ E := Nat.cast_pos.mp (bot_le.trans_lt he')
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos hn'
  have hn'' := hdrop.trans_le (min_le_right _ _)
  have hfin := ne_of_lt (hn''.trans_le le_top)
  rw [←mul_div_cancel_right₀ s D.chi_pos.ne',←D.natural_entropy (s:=s) (fun _ => rfl)] at hn''
  have ho : ∀ n, Function.Injective (D.F (n:=n)) := by
    intro n v w he
    apply hfree n
    funext x
    exact (D.eval_word v x).trans ((congrFun he x).trans (D.eval_word w x).symm)
  obtain ⟨V,h₀,h₁,hv,hg,hy,hF⟩ := canonical D hf (D.free_lists ho) hk hn hh he' hn''
  unfold Carrier at hg hy
  rw [ENNReal.ofReal_toReal hfin] at hg hy
  exact ⟨V,h₀,h₁,hv,hg,hy,hF⟩

end FixedSlices
