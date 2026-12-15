import SimilarityDimension.Automaton

/-! Arithmetic coding of the actual similarity parameters. Appending on the right acts linearly. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {A E I : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {n : ℕ}

namespace SIFS
variable (D : SIFS A E)

def attach (a : W A 1) : Param E →ₗ[ℝ] Param E where
  toFun z := ((D.L a)⁻¹ • z.1 + z.2 (D.P a), z.2.comp (mat (D.O a)))
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,ContinuousLinearMap.add_apply,smul_add]
      abel
    · exact ContinuousLinearMap.add_comp _ _ _
  map_smul' c x := by
    apply Prod.ext
    · change (D.L a)⁻¹ • (c • x.1) + c • x.2 (D.P a) =
        c • ((D.L a)⁻¹ • x.1 + x.2 (D.P a))
      rw [smul_add,smul_comm]
    · exact (ContinuousLinearMap.smul_comp _ _ _).symm

omit [FiniteDimensional ℝ E] in
lemma par_attach (x : W A n) (a : W A 1) :
    D.par (cat (x,a)) = D.attach a (D.par x) := by
  apply Prod.ext
  · exact D.P_cat _
  · change mat (D.O _) = _
    rw [D.O_cat]
    rfl

theorem par_comb (T : I → Param E →ₗ[ℝ] ℝ) :
    ∃ Z : Finset ℝ, ∀ n (x : W A n) i,
      Comb (products Z (n+2)) ((finrank ℝ (Param E))^(n+1)) (T i (D.par x)) :=
  output_comb (fun _ => D.par) D.attach T (fun _ => D.par_attach)

omit [FiniteDimensional ℝ E] in
theorem supply (I : Type*) [Fintype I] :
    ∃ r : ℕ, ∀ n : ℕ, Ground (D.law n) I (r*(n+1)) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun a => (D.μ.p a)⁻¹)).bddAbove
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max C (cutPrice I)) (by norm_num : (1:ℝ)<2)
  rw [max_lt_iff] at hr
  refine ⟨r,fun n => ⟨hr.2.le.trans (pow_le_pow_right₀ (by norm_num)
    (Nat.le_mul_of_pos_right _ (by omega))),fun x => ?_⟩⟩
  have hp (a) : 1 ≤ 2^r * D.μ.p a := by
    rw [←inv_le_iff_one_le_mul₀ (D.pos a)]
    exact (hC (Set.mem_range_self a)).trans hr.1.le
  have hh := one_le_prod (s:=univ) (f:=fun i => (2:ℝ)^r * D.μ.p (x i)) (fun i _ => hp (x i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ (Nat.le_succ _))) ((D.law n).nn x))

end SIFS

end SimilarityDimension
