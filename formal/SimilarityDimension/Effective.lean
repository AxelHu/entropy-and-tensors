import SimilarityDimension.ParCode

/-! Polynomially many effective moving levels for any fixed linear measurements of the full parameter. -/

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

lemma size_words (A I : Type*) [Fintype A] [Fintype I] (n : ℕ) :
    Fintype.card (W A n × W A n × I) ≤
      2^((Fintype.card A*n)+(Fintype.card A*n+Fintype.card I)) := by
  simp only [W,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add,pow_mul]
  have ha := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=Fintype.card A)).le n
  exact Nat.mul_le_mul ha (Nat.mul_le_mul ha Nat.lt_two_pow_self.le)

lemma size_gain (q n : ℕ) : q^(n+1)+q^(n+1) ≤ 2^(q*(n+1)+1) := by
  rw [pow_succ 2,pow_mul]
  have h := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le (n+1)
  omega

theorem effective_scales (T : I → Param E →ₗ[ℝ] ℝ) :
    ∃ r C d : ℕ, (∀ n, Ground (D.law n) I (r*(n+1))) ∧
      ∀ (n s : ℕ) (S : Finset ℕ),
        Occupies (fun x : W A n => fun i => T i (D.par x)) (3*(r*(n+1))) s S →
        S.card ≤ C*(n+3)^d := by
  obtain ⟨r,hr⟩ := D.supply I
  obtain ⟨Z,hz⟩ := D.par_comb T
  let q := finrank ℝ (Param E)
  let c := 2*Fintype.card A+Fintype.card I+q+3
  refine ⟨r,(3*r+1)*c,Z.card+2,hr,fun n s S h => ?_⟩
  have h1 : 3*(r*(n+1))+1 ≤ (3*r+1)*(n+3) := by nlinarith
  have h2 : Fintype.card A*n+(Fintype.card A*n+Fintype.card I)+(q*(n+1)+1)+2 ≤
      c*(n+3) := by unfold c; nlinarith
  have h3 : (products Z (n+2)).card ≤ (n+3)^Z.card := prod_size Z _
  refine (count_occupied h (hz n) (size_words A I n) (size_gain q n)).trans ?_
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)).trans_eq ?_
  rw [pow_add]
  ring

end SIFS

end SimilarityDimension
