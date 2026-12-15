import AffineEmbeddings.Words

/-! Clear the common denominator by concatenating target words. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical
namespace RationalCone
variable {A F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Finset A} {β : A → ℝ} {ψ : A → Sim F} {a b : ℝ}

lemma clearing (ψ : A → Sim F) (y : A → ℚ) (hy : ∀ i ∈ I, 0 ≤ y i) :
    ∃ n : ℕ, 0 < n ∧ ∃ v : List A, n*value (logs ψ) I y = Real.log (word ψ v).r := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1,one_pos,[],by simp [value]⟩
  | @insert i I hi ih =>
    obtain ⟨n,hn,v,hv⟩ := ih (fun j hj => hy _ (mem_insert_of_mem hj))
    obtain ⟨d,hd,k,hk⟩ := positive_mul (y i) (hy _ (mem_insert_self _ _))
    obtain ⟨u,hu⟩ := repeat_word ψ [i] (n*k)
    obtain ⟨w,hw⟩ := repeat_word ψ v d
    refine ⟨d*n,Nat.mul_pos hd hn,u++w,?_⟩
    have he : value (logs ψ) (insert i I) y =
        (y i:ℝ)*Real.log (ψ i).r + value (logs ψ) I y := sum_insert hi
    rw [he,word_r_cat,Real.log_mul (word ψ u).ne (word ψ w).ne,hu,hw,Real.log_pow,
      Real.log_pow,word_r_cons,word_r_nil,mul_one,← hv,Nat.cast_mul,Nat.cast_mul,← hk]
    ring

lemma hit (h : expresses (logs ψ) I (Real.log a)) (ha : 0 < a) (hlt : a < 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ v : List A, v ≠ [] ∧ a^n = (word ψ v).r := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨n,hn,v,hv⟩ := clearing ψ w hw
  have hpow : a^n = (word ψ v).r := by
    apply Real.log_injOn_pos (show 0 < a^n from pow_pos ha n) (word ψ v).pos
    rw [Real.log_pow,← he,hv]
  refine ⟨n,hn,v,?_,hpow⟩
  rintro rfl
  exact (pow_lt_one₀ ha.le hlt hn.ne').ne hpow

end RationalCone
end AffineEmbeddings
