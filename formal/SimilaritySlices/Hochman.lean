import SimilaritySlices.UpperSet
import SimilaritySlices.Drop

/-! The exact-overlap trichotomy, in ordinary set and word notation. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module MeasureTheory

theorem hochman_1_3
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
      ∃ x ∈ X, dimH {z ∈ X | z - x ∈ V} = finrank ℝ V) := by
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
  · have h (a : A) : Set.MapsTo (D.letter a) X X := by
      intro x hxa
      exact hh.ge (Set.mem_iUnion.mpr ⟨a,x,hxa,rfl⟩)
    obtain ⟨V,h₀,h₁,hv,hg⟩ := D.drop_slices hk hn h hf (fun _ => rfl) ho he
    have hbot := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h₀)
    have htop := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h₁)
    rw [finrank_bot] at hbot
    rw [finrank_top] at htop
    obtain ⟨x,hx',hxd⟩ := hg.exists
    exact Or.inr ⟨V,hbot,htop,hv,x,hx',hxd⟩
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

end SimilarityDimension
