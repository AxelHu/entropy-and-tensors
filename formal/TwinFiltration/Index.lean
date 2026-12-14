import TwinFiltration.Coprime
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Express the index bound by finite tests on the input group. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule Filter Function
open LayerCriterion BiasCompression
noncomputable section
universe w v j
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {U : Submodule ℤ A}
  {c : ℝ}

def Sized (U : Submodule ℤ A) (c : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ f : Fin n → A, (∀ i j, f i - f j ∈ U → i = j) → Real.log n ≤ c

lemma Sized.comap (h : Sized U c) (g : B →ₗ[ℤ] A) : Sized (U.comap g) c := by
  intro n hn f hf
  exact h hn (fun i => g (f i)) (fun i j e => hf i j (by
    rw [Submodule.mem_comap,map_sub];exact e))

lemma Sized.transfer (h : Sized U c) {g : A →ₗ[ℤ] B} (hg : Surjective g)
    {D : Submodule ℤ B} (hd : U ≤ D.comap g) : Sized D c := by
  intro n hn f hf
  choose a ha using fun i => hg (f i)
  exact h hn a (fun i j e => hf i j (by
    have s := hd e
    rwa [Submodule.mem_comap,map_sub,ha,ha] at s))

lemma Sized.of_finite [Finite (A ⧸ U)] (h : vol (A ⧸ U) ≤ c) : Sized U c := by
  intro n hn f hf
  have hi : Injective (fun i => U.mkQ (f i)) :=
    fun i j e => hf i j ((Submodule.Quotient.eq _).mp e)
  have b := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_fin] at b
  exact (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast b)).trans h

lemma Sized.test (h : Sized U c) {n : ℕ} (hn : 0 < n) (f : Fin n → (A ⧸ U))
    (hf : Injective f) : Real.log n ≤ c := by
  choose a ha using fun i => U.mkQ_surjective (f i)
  exact h hn a (fun i j e => hf (by
    rw [←ha i,←ha j];exact (Submodule.Quotient.eq U).mpr e))

lemma Sized.finite (h : Sized U c) : Finite (A ⧸ U) := by
  by_contra! hi
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp c)
  have hp : 0 < (n:ℝ) := (Real.exp_pos c).trans hn
  have e := Infinite.natEmbedding (A ⧸ U)
  exact (not_lt_of_ge (h.test (by exact_mod_cast hp : 0 < n)
    (fun j => e j.val) (fun _ _ eq => Fin.ext (e.injective eq))))
      ((Real.lt_log_iff_exp_lt hp).mpr hn)

lemma Sized.bound (h : Sized U c) : vol (A ⧸ U) ≤ c := by
  haveI := h.finite
  exact h.test Nat.card_pos _ (Finite.equivFinOfCardEq (α:=A ⧸ U) rfl).symm.injective

lemma Sized.budget_le [Finite A] (h : Sized U c) : budget U ≤ c := by
  simpa only [budget,vol,quotient_size] using h.bound

lemma Sized.of_budget [Finite A] (h : budget U ≤ c) : Sized U c := by
  letI : Finite (A ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  apply Sized.of_finite
  rw [vol,quotient_size]
  exact h

end
end TwinFiltration.Tensor
