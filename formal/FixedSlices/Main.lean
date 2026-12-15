import FixedSlices.GoodSet

/-! The full-dimensional version, with a compact all-fibres witness and a fixed direction. -/

noncomputable section
namespace FixedSlices
open SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module MeasureTheory

theorem fixed_slices
    {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (r : A → ℝ) (U : A → E ≃ₗᵢ[ℝ] E) (b : A → E)
    (hr : ∀ a, 0 < r a) (hc : ∀ a, r a < 1)
    (hf : ∀ (z : E) (V : Submodule ℝ E),
      (∀ a x, x-z ∈ V → b a + r a • U a x - z ∈ V) → V = ⊤)
    (X : Set E) (hk : IsCompact X) (hn : X.Nonempty)
    (hx : X = ⋃ a, (fun x => b a + r a • U a x) '' X)
    (s : ℝ) (hs : 0 ≤ s) (ht : ∑ a, r a ^ s = 1) :
    dimH X = min (finrank ℝ E : ENNReal) (ENNReal.ofReal s) ∨
    (∃ n : ℕ, 0 < n ∧ ∃ v w : Fin n → A, v ≠ w ∧ ∀ x : E,
      (List.ofFn v).foldr (fun a y => b a + r a • U a y) x =
      (List.ofFn w).foldr (fun a y => b a + r a • U a y) x) ∨
    (∃ V : Submodule ℝ E, 0 < finrank ℝ V ∧ finrank ℝ V < finrank ℝ E ∧
      (∀ a x, x ∈ V → U a x ∈ V) ∧
      let G := {x ∈ X | dimH {z ∈ X | z-x ∈ V} = finrank ℝ V}
      dimH G = dimH X ∧ (dimH (Vᗮ.starProjection '' G) + finrank ℝ V = dimH X) ∧
      ∃ F : Set E, F ⊆ G ∧ IsCompact F ∧ dimH F = dimH X ∧
        (dimH (Vᗮ.starProjection '' F) + finrank ℝ V = dimH X) ∧
        ∀ x ∈ F, dimH {z ∈ F | z-x ∈ V} = finrank ℝ V) := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let p (a : A) := r a ^ s
  have hp (a : A) : 0 < p a := Real.rpow_pos_of_pos (hr _) _
  let D : SIFS A E := ⟨⟨p,fun a => (hp a).le,ht⟩,hp,r,U,b,hr,hc⟩
  have hh : X = ⋃ a, D.letter a '' X := hx
  have hu := D.set_upper hk hh.le hs (fun _ => rfl)
  rcases hu.eq_or_lt with he|he
  · exact Or.inl (he.trans (min_comm _ _))
  right
  by_cases ho : ∀ n, Function.Injective (D.F (n:=n))
  · have he' := he.trans_le (min_le_right _ _)
    have hn' : 0 < finrank ℝ E := Nat.cast_pos.mp (bot_le.trans_lt he')
    letI : Nontrivial E := Module.nontrivial_of_finrank_pos hn'
    have hn'' := he.trans_le (min_le_left _ _)
    rw [←mul_div_cancel_right₀ s D.chi_pos.ne',←D.natural_entropy (s:=s) (fun _ => rfl)] at hn''
    obtain ⟨V,h₀,h₁,hv,F,_,hF,hD,hg,hf',hi,hx'⟩ :=
      fixed_core D hf (D.free_lists ho) hk hn hh he' hn''
    exact Or.inr ⟨V,h₀,h₁,hv,hx',all_parameters V h₀ hk hi hg,F,hi,hF,hD,hg,hf'⟩
  · obtain ⟨n,hf'⟩ := not_forall.mp ho
    rw [Function.Injective] at hf'
    push Not at hf'
    obtain ⟨v,w,he',hne⟩ := hf'
    have hn' : 0 < n := by
      by_contra! h
      obtain rfl := Nat.eq_zero_of_le_zero h
      exact hne (Subsingleton.elim _ _)
    refine Or.inl ⟨n,hn',v,w,hne,fun x => ?_⟩
    exact (D.eval_word v x).trans ((congrFun he' x).trans (D.eval_word w x).symm)

end FixedSlices
