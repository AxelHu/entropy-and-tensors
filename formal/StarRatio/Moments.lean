import StarRatio.Tangent

/-! Angular moment recursion and comparison with the three-dimensional model. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000

variable (E) in
def pole : Shell E :=
  let b := stdOrthonormalBasis ℝ E
  let i : Fin (finrank ℝ E) := ⟨0, finrank_pos⟩
  ⟨b i, by rw [mem_sphere,dist_zero_right,b.orthonormal.norm_eq_one]⟩

variable (E) in
def mom (n : ℕ) := ∫ x, ⟪(pole E:E),(x:E)⟫^n ∂uniform E

lemma mom_eq (x : Shell E) (n : ℕ) :
    (∫ u, ⟪(x:E),(u:E)⟫^n ∂uniform E) = mom E n :=
  zonal x (pole E) (fun t => t^n)

variable (E)

lemma mom_zero : mom E 0=1 := by simp [mom]

lemma mom_odd (n : ℕ) : mom E (2*n+1)=0 := by
  let x : Shell E := ⟨-(pole E:E),by rw [mem_sphere,dist_zero_right,norm_neg,norm_shell]⟩
  have h := mom_eq x (2*n+1)
  change (∫ u, ⟪-(pole E:E),(u:E)⟫^(2*n+1) ∂uniform E) = mom E _ at h
  simp only [inner_neg_left,Odd.neg_pow (show Odd (2*n+1) by exact ⟨n,rfl⟩),integral_neg] at h
  unfold mom at h ⊢
  linarith

lemma mom_rec (n : ℕ) :
    ((n:ℝ)+finrank ℝ E)*mom E (n+2) = (n+1:ℝ)*mom E n := by
  let b := stdOrthonormalBasis ℝ E
  let i : Fin (finrank ℝ E) := ⟨0,finrank_pos⟩
  let a := fun (j : Fin (finrank ℝ E)) (u : Shell E) => ⟪b j,(u:E)⟫
  have ha (j) : Continuous (a j) := continuous_const.inner continuous_subtype_val
  have hm (k : ℕ) : (∫ u, a i u^k ∂uniform E) = mom E k := rfl
  have he (j) : (n+1:ℝ)*(∫ u, a i u^n * a j u^2 ∂uniform E) =
      mom E (n+2) + if i = j then n*mom E (n+2) else 0 := by
    by_cases hij : i=j
    · subst j
      simp only [← pow_add,hm,↓reduceIte]
      ring
    · rw [if_neg hij,add_zero,← hm]
      exact tangent _ _ (b.orthonormal.inner_eq_zero hij)
        ((b.orthonormal.norm_eq_one i).trans (b.orthonormal.norm_eq_one j).symm) n
  have hs (u : Shell E) : (∑ j, a i u^n * a j u^2) = a i u^n := by
    have hh : ∑ j, a j u^2 = 1 := by
      have hl := b.sum_inner_mul_inner (u:E) (u:E)
      simp only [real_inner_self_eq_norm_sq,norm_shell,one_pow] at hl
      simp_rw [a,pow_two]
      simp_rw [← real_inner_comm (u:E)] at hl
      exact hl
    rw [← mul_sum,hh,mul_one]
  have h := sum_congr (rfl : (univ : Finset (Fin (finrank ℝ E)))=univ) (fun j _ => he j)
  rw [← mul_sum,← integral_finset_sum _ (fun j _ => avg_int (by fun_prop))] at h
  simp only [hs,hm,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,↓reduceIte] at h
  linarith

lemma mom_nonneg (n : ℕ) : 0 ≤ mom E (2*n) := by
  unfold mom
  apply integral_nonneg
  intro u
  change 0 ≤ ⟪(pole E:E),(u:E)⟫^(2*n)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

lemma mom_ub (hd : 3 ≤ finrank ℝ E) (n : ℕ) :
    ((2:ℝ)*n+1)*mom E (2*n) ≤ 1 := by
  induction n with
  | zero => simp [mom_zero]
  | succ n ih =>
    have hr := mom_rec E (2*n)
    have hp : (3:ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
    rw [show 2*(n+1)=2*n+2 from by omega,Nat.cast_succ]
    push_cast at hr
    have hh := mom_nonneg E (n+1)
    rw [Nat.mul_succ] at hh
    nlinarith [mul_le_mul_of_nonneg_right hp hh]

lemma mom_three (hd : finrank ℝ E=3) (n : ℕ) :
    ((2:ℝ)*n+1)*mom E (2*n)=1 := by
  induction n with
  | zero => simp [mom_zero]
  | succ n ih =>
    have hr := mom_rec E (2*n)
    rw [hd] at hr
    rw [show 2*(n+1)=2*n+2 from by omega,Nat.cast_succ]
    push_cast at hr
    linarith

end StarRatio
