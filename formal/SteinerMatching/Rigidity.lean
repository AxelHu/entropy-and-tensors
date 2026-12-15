import SteinerMatching.NoBlossoms
import SteinerMatching.ExactMoment

/-! Equality forces all radii equal and a single positive distance. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
set_option maxHeartbeats 1600000
local notation "k" => (Fintype.card ι : ℝ)
local notation "d" => (finrank ℝ E : ℝ)


lemma strict_factor {D : ℝ} (hd : 1 < D) : 1 < factor D := by
  have hv : 1 < 2*D/(D+1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  nlinarith [factor_sq (by linarith : 0 ≤ D),factor_pos (by linarith : 0 < D)]

lemma pair_equal {r s a b x c z : ℝ} (he : Edge r s x z) (hc : 1<c) (ha : a=c*r)
    (hb : b=c*s) (ht : r⁻¹*s⁻¹*(low r s x*high r s x+((a^2-r^2)-(b^2-s^2))^2) ≤ 0) :
    r=s ∧ (x=0 ∨ x=2*r) := by
  have hr := he.left
  have hs := he.right
  have hn := mul_nonneg he.low_nonneg he.high_nonneg
  have h := nonpos_of_mul_nonpos_right ht (by positivity)
  have hp : (a^2-r^2)-(b^2-s^2)=0 := by nlinarith only [h,hn]
  have hr' : (c^2-1)*(r^2-s^2)=0 := by rw [ha,hb] at hp;linarith only [hp]
  have hq := (mul_eq_zero.mp hr').resolve_left (by nlinarith)
  have hsum : r=s := by nlinarith
  have hm : low r s x*high r s x=0 := by linarith [sq_nonneg ((a^2-r^2)-(b^2-s^2))]
  have hx : 0 ≤ x := he.price.trans he.le_dist
  refine ⟨hsum,?_⟩
  unfold low high at hm
  rcases mul_eq_zero.mp hm with h|h
  · left;rw [hsum] at h;nlinarith
  right;rw [← hsum] at h;nlinarith

lemma term_zero {t : ι → ι → ℝ} (hn : ∀ i j, 0 ≤ t i j)
    (ht : total t ≤ 0) (i j : ι) : t i j ≤ 0 := by
  have hn' (a) : 0 ≤ ∑ b, t a b := sum_nonneg fun b _ => hn a b
  have h := single_le_sum (f:=t i) (fun a _ => hn i a) (mem_univ j)
  have h' := single_le_sum (f:=fun a => ∑ b, t a b) (fun a _ => hn' a) (mem_univ i)
  unfold total at ht
  linarith only [h,h',ht]

variable [DecidableEq ι] [FiniteDimensional ℝ E]
lemma Table.equal (a : Table ι) (x : ι → E) (hx : ∀ i j, a.x i j=dist (x i) (x j))
    (hs : ∑ i, (a.r i)⁻¹ • x i=0) (hd : 1<d) (hf : factor d ≤ ∑ i, ‖x i‖) :
    (∀ i, ‖x i‖=factor d*a.r i) ∧
    (∀ i j, a.r i=a.r j ∧ (a.x i j=0 ∨ a.x i j=2*a.r i)) := by
  have hd' : 0<d := by linarith
  have hsq : bill d 0=(factor d)^2 := by rw [bill_factor hd'.le];ring
  let w := fun i => (a.r i)⁻¹
  let T := fun i j => w i*w j*(low (a.r i) (a.r j) (a.x i j)*high (a.r i) (a.r j) (a.x i j)+
    ((‖x i‖^2-(a.r i)^2)-(‖x j‖^2-(a.r j)^2))^2)
  have ht : total T ≤ 2*(1-(quad w x-1)^2-energy w x) := by
    unfold T w;simp_rw [hx];exact (exact_second a.pos a.norm hs).le
  have ht' (i j) : 0 ≤ T i j := by
    exact mul_nonneg (mul_nonneg (inv_pos.mpr (a.pos i)).le (inv_pos.mpr (a.pos j)).le)
      (add_nonneg (mul_nonneg (a.edge i j).low_nonneg (a.edge i j).high_nonneg) (sq_nonneg _))
  have h0 : 0 ≤ total T := div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    ht' i j) (by norm_num)
  have hr := trace_rank (stdOrthonormalBasis ℝ E) w x
  rw [Fintype.card_fin] at hr
  have hv : bill d 0 ≤ quad w x := by
    rw [hsq]
    exact (pow_le_pow_left₀ (factor_pos hd').le hf 2).trans (centered_cost a.pos a.norm x)
  have hu : quad w x ≤ (factor d)^2 := by
    rw [← hsq]
    by_contra! habs
    have hb := strict_payment hd' (by norm_num : (0:ℝ)≤5/18) habs hr ht
    linarith
  have hl := linear_norm a.pos a.norm (factor_pos hd') hf hu
  have hw := weak_payment hd' (by norm_num : (0:ℝ)≤5/18) hv hr ht
  refine ⟨hl,fun i j => pair_equal (a.edge i j) (strict_factor hd) (hl i) (hl j) ?_⟩
  exact term_zero ht' (by linarith only [hw]) i j

end SteinerMatching
