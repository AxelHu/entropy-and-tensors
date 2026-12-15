import SimilarityDimension.QuadAge

/-! A geometric sum of the moved-endpoint indicators pays for every scaled pair distance, even after changing the cell partition. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω : Type*} [Fintype Ω]

def credit (k j : ℕ) := if j ≤ k then ((2:ℝ)^j/2^k) else 0
lemma credit_nn (k j : ℕ) : 0 ≤ credit k j := by unfold credit; split <;> positivity

def voucher (S : Finset ℕ) (f : ℕ → Ω → Prop) (B : ℝ) (j : ℕ) (x : Ω) :=
  √B * ∑ k ∈ S, credit k j * mark (f k x)

omit [Fintype Ω] in
lemma voucher_nn (S : Finset ℕ) (f : ℕ → Ω → Prop) (B : ℝ) (j : ℕ) (x : Ω) :
    0 ≤ voucher S f B j x :=
  mul_nonneg (sqrt_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (credit_nn _ _) (mark_nn _))

omit [Fintype Ω] in
lemma voucher_hit {S : Finset ℕ} {f : ℕ → Ω → Prop} {B d : ℝ} {k j : ℕ}
    (hd : 0 ≤ d) (hb : 4^k*d ≤ B) (hk : k ∈ S) (hj : j ≤ k) {x : Ω} (hx : f k x) :
    √(4^j*d) ≤ voucher S f B j x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun k => credit k j * mark (f k x))
      (fun _ _ => mul_nonneg (credit_nn _ _) (mark_nn _)) hk) (sqrt_nonneg B))
  dsimp only
  rw [credit,if_pos hj,mark_true hx,mul_one,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt ((by positivity : 0 ≤ 4^k*d).trans hb),div_pow,
    ←pow_mul,←pow_mul,mul_comm j 2,mul_comm k 2,pow_mul,pow_mul]
  norm_num
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 4^j by positivity)]

lemma voucher_sum (S : Finset ℕ) (f : ℕ → Ω → Prop) (B : ℝ) (μ : Law Ω) (T : ℕ) :
    (∑ j ∈ range T, mean μ (voucher S f B j)) ≤
      2 * √B * ∑ k ∈ S, mean μ (fun x => mark (f k x)) := by
  unfold voucher
  simp only [mean_left,mean_sum]
  rw [←mul_sum,sum_comm,mul_comm (2:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun k _ => by
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (decay_card k T) (mean_nn _ fun _ => mark_nn _)

lemma enough_shells (d : Ω → Ω → ℝ) (B : ℝ) :
    ∃ S : Finset ℕ, ∀ x y, 0 < d x y → ∀ k : ℕ, 4^k*d x y ≤ B → k ∈ S := by
  let K x y := ⌊log (B/d x y)/log 4⌋₊
  refine ⟨(univ ×ˢ univ).biUnion (fun x => range (K x.1 x.2+1)),
    fun x y h k hk => mem_biUnion.mpr ⟨(x,y),by simp,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩⟩
  refine Nat.le_floor ((le_div_iff₀ log4pos).mpr ?_)
  rw [←log_pow]
  exact Real.log_le_log (by positivity) ((le_div_iff₀ h).mpr hk)

end SimilarityDimension
