import SteinerMatching.Rows

/-! An intrinsic equality criterion: one distance and balanced multiplicities. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
set_option maxHeartbeats 1600000
local notation "k" => (Fintype.card ι : ℝ)
local notation "d" => (finrank ℝ E : ℝ)

variable [FiniteDimensional ℝ E]

def Regular (x : ι → E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ i j, x i≠x j → dist (x i) (x j)=2*r) ∧
    ∀ i, Nat.card {j // x j=x i} * (finrank ℝ E+1) = Fintype.card ι

omit [FiniteDimensional ℝ E] in
lemma shift_eq {t : ℝ} (ht : 0 < t) (q x y : E) :
    t • x-q=t • y-q ↔ x=y := by
  rw [sub_left_inj]
  exact (smul_right_injective E ht.ne').eq_iff

omit [FiniteDimensional ℝ E] [Fintype ι] in
lemma shift_count {t : ℝ} (ht : 0 < t) (q : E) (x : ι → E) (i : ι) :
    Nat.card {j // t • x j-q=t • x i-q}=Nat.card {j // x j=x i} := by
  simp_rw [shift_eq ht]

omit [FiniteDimensional ℝ E] in
lemma shift_regular {t : ℝ} (ht : 0 < t) (q : E) (x : ι → E) :
    Regular (fun i => t • x i-q) ↔ Regular x := by
  constructor
  · rintro ⟨r,hr,h,hm⟩
    refine ⟨r/t,by positivity,?_,?_⟩
    · intro i j hij
      have he := h i j (mt (shift_eq ht _ _ _).mp hij)
      rw [dist_sub_right,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht] at he
      rw [← mul_div_assoc,eq_div_iff ht.ne',mul_comm]
      exact he
    intro i
    simpa only [shift_count ht q x] using hm i
  rintro ⟨r,hr,h,hm⟩
  refine ⟨t*r,by positivity,?_,?_⟩
  · intro i j hij
    rw [dist_sub_right,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht,
      h i j (mt (shift_eq ht _ _ _).mpr hij)];ring
  intro i
  simpa only [shift_count ht q x] using hm i

omit [FiniteDimensional ℝ E] in
lemma middle [Nonempty ι] (x : ι → E) : ∃ q : E, ∑ i, (x i-q)=0 := by
  have hk : 0 < k := by exact_mod_cast Fintype.card_pos
  refine ⟨k⁻¹ • ∑ i,x i,?_⟩
  rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_inv_smul₀ hk.ne',sub_self]

omit [FiniteDimensional ℝ E] in
lemma regular_lower [Nonempty ι] (x : ι → E) (hd : 0 < d) (hx : Regular x) (y : E)
    (σ : ι → ι) : factor d*(∑ i,dist (x i) (x (σ i))) ≤ 2*(∑ i,dist (x i) y) := by
  obtain ⟨q,hq⟩ := middle x
  let u (i) := x i-q
  have hu : Regular u := by simpa only [one_smul,u] using
    (shift_regular (by norm_num : (0:ℝ)<1) q x).mpr hx
  obtain ⟨r,hr,h,hm⟩ := hu
  have he := balanced_back u hd hr h hq (fun i => by exact_mod_cast hm i)
  have hb := inflate_star (mul_pos (factor_pos hd) hr) u he hq (fun _ => 1)
    (fun _ => le_rfl) (y-q)
  simp only [one_smul,u,dist_sub_right] at hb
  have hl (i) : dist (x i) (x (σ i)) ≤ 2*r := by
    rw [← dist_sub_right (x i) (x (σ i)) q]
    change dist (u i) (u (σ i)) ≤ 2*r
    by_cases hi : u i=u (σ i)
    · rw [hi,dist_self];positivity
    exact (h _ _ hi).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i _ => by linarith only [mul_le_mul_of_nonneg_left (hl i) (factor_pos hd).le]

end SteinerMatching
