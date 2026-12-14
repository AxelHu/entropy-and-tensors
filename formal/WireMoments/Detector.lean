import WireMoments.Close

/-! Exact pentagon exponent sum and single-level test. -/
namespace WireMoments.Stencil
open Finset FourCopies
variable {I K : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
  (p : Stencil I n) [CommRing K] [Fintype K] [DecidableEq K]
  (χ : AddChar K ℂ) (faithful : ∀ x, χ x=1 ↔ x=0)

noncomputable def pay (z : p.Box K) :=
  if z.1=0 then
    if z.2.1=0 then χ (2^n*z.2.2.1*z.2.2.1)*(Fintype.card (I → K):ℂ)^2 else 0
  else 0

include faithful in
theorem settled (z : Spin I K) :
    inner χ p.T p.S p.R p.W z = p.pay χ (p.record z) := by
  rcases z with ⟨x,y,v⟩
  rw [closed χ faithful]
  have eq (R P : Equiv.Perm I) (w : I → K) :
      (fun i : {i // i≠p.a} => arm R P w v i.val) = 0 ↔ arm R P w v=0 := by
    refine ⟨fun h => pivot p.a (fun i hi => congrFun h ⟨i,hi⟩),?_⟩
    intro h
    rw [h]
    rfl
  simp only [pay,record,twist,eq]
  by_cases ex : arm p.R p.W x v=0
  · by_cases ey : arm (p.T.trans p.R) p.S y v=0
    · rw [p.output ex ey]
      simp [ex,ey]
    · simp [ey]
  · simp [ex]

noncomputable def raw : ℂ :=
  ∑ z : Spin I K, inner χ p.T p.S p.R p.W z

include faithful in
theorem detector :
    p.raw χ =
      (Fintype.card (Free n K):ℂ) * (∑ u : K, χ (2^n * u * u)) *
      (Fintype.card (I → K):ℂ)^2 := by
  let e := Equiv.ofBijective (@record I K _ n p _) p.chart
  calc
    _ = ∑ z : p.Box K, p.pay χ z := by
      apply Fintype.sum_equiv e
      intro z
      exact p.settled χ faithful z
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_eq_single_of_mem (0:p.Less K) (mem_univ _)]
      · rw [Fintype.sum_prod_type,sum_eq_single_of_mem (0:p.Less K) (mem_univ _)]
        · rw [Fintype.sum_prod_type]
          simp only [pay,if_true,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul,
            mul_assoc]
        · intro i _ hi
          simp [pay,hi]
      · intro i _ hi
        simp [pay,hi]

theorem exact_level (k : ℕ) (ψ : AddChar (Cyc k) ℂ) (full : ∀ x, ψ x=1 ↔ x=0) :
    p.raw ψ=0 ↔ n=k := by
  rw [p.detector ψ full]
  simpa [freq,weighted,Fintype.card_ne_zero] using level_iff n k ψ full

end WireMoments.Stencil
