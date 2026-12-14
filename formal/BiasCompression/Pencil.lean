import BiasCompression.Eigenspaces

/-! A Schur-type inequality for a pencil of module homomorphisms.
No generic rank is used. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable {I : Type*} (s : I → R)
  (U : Submodule R M) (H : Submodule R N) (D A : M →ₗ[R] N)
variable [Finite M]

lemma eig_vol (st : (cut U H D).map A ≤ H)
    (sep : ∀ i j, i ≠ j → IsUnit (s i - s j)) (J : Finset I) :
    ∑ i ∈ J, (vol (eig s U H D A i) - vol (cut U H D)) =
      vol (spanAt s U H D A J) - vol (cut U H D) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [spanAt]
  | @insert i J hi ih =>
    have he : spanAt s U H D A (insert i J) = eig s U H D A i ⊔ spanAt s U H D A J := by
      rw [spanAt,spanAt,Finset.sup_insert,sup_left_comm]
    have h := modulus (eig s U H D A i) (spanAt s U H D A J)
    rw [independent s U H D A st sep J i hi] at h
    rw [sum_insert hi, ih, he]; linarith

variable [Finite N]
theorem independent_bound (st : (cut U H D).map A ≤ H)
    (sep : ∀ i j, i ≠ j → IsUnit (s i - s j)) (J : Finset I) :
    ((J.card:ℝ)-1) * rk U H D ≤ ∑ i ∈ J, rk U H (A+s i • D) := by
  have h := eig_vol s U H D A st sep J
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  simp only [rk_ker,sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold eig cut at h
  linarith [mono (capAt s U H D A J)]

variable (L : Submodule R N)
omit [Finite M] [Finite N] in
lemma shift (lh : L ≤ H) (hit : H ≤ grow U L A) :
    rk U L A = (vol H - vol L) + rk U H A := by
  have e : H ⊔ U.map A = L ⊔ U.map A :=
    le_antisymm (sup_le hit le_sup_right) (sup_le_sup_right lh _)
  rw [rk,rk,e]; ring

omit [Finite M] in
lemma predict (lh : L ≤ H) (st : (cut U H D).map A ≤ H) :
    rk (cut U L D) (grow U L D) A ≤
      (vol H - vol L) + rk U H D - rk U L D := by
  have h : grow (cut U L D) (grow U L D) A ≤ grow U H D := by
    apply sup_le (sup_le_sup_right lh _)
    apply le_trans _ le_sup_left
    apply le_trans _ st
    exact Submodule.map_mono (inf_le_inf_left _ (Submodule.comap_mono lh))
  have m := mono h
  unfold grow at *
  unfold rk; linarith

theorem pencil (sep : ∀ i j, i ≠ j → IsUnit (s i - s j)) (J : Finset I) :
    ((J.card:ℝ)-1) * rk U L D + (J.card:ℝ) * rk (cut U L D) (grow U L D) A ≤
      ∑ i ∈ J, rk U L (A+s i • D) := by
  let W := stable U L D A
  have st : (cut U W D).map A ≤ W := stable_step U L D A
  have lh : L ≤ W := stable_start U L D A
  have h := independent_bound s U W D A st sep J
  have a := predict U W D A L lh st
  have b : rk U W D ≤ rk U L D := by
    rw [rk_ker,rk_ker]
    exact sub_le_sub_left (mono (inf_le_inf_left _ (Submodule.comap_mono lh))) _
  have e (i : I) : rk U L (A+s i • D) = (vol W-vol L)+rk U W (A+s i • D) :=
    shift U W _ L lh (stable_hit U L D A (s i))
  simp only [e,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) J.card)]

end
end BiasCompression
