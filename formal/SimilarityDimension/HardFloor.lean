import SimilarityDimension.Weather

/-! The surcharge forbids all cuts without a coordinate witness at the same or an exponentially close scale. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real AffineOverlap
variable {Ω R I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

variable {μ : Law Ω} {w : Ω → ℝ} {k k' : Ω → Ω} {X : Ω → I → ℝ}

def Ground (μ : Law Ω) (I : Type*) [Fintype I] (r : ℕ) :=
  cutPrice I ≤ 2^r ∧ ∀ x, 1 ≤ 2^r * μ.p x

lemma MovingStep.floor (M : MovingStep μ w k k' X) {r : ℕ} (h : Ground μ I r)
    (x y : Ω) (he : k x = k y) (hh : k' x ≠ k' y) :
    ∃ a, 1 ≤ 4^(3*r) * |X x a-X y a| := by
  obtain ⟨a,ha,hi⟩ := M.hit _ _ he hh
  have hw : μ.p x * μ.p y ≤ (within μ k).w x y := by
    change _ ≤ both μ k x y
    rw [both,if_pos he.symm]
    have hp := pos_of_mul_pos_right (zero_lt_one.trans_le (h.2 x)) (by positivity)
    exact le_div_self (mul_nonneg (μ.nn x) (μ.nn y)) (hp.trans_le (μ.self_le _ _))
      (m_cap _ _)
  have hc : μ.p x * μ.p y * M.charge x y ≤ 2^r := by
    refine (mul_le_mul_of_nonneg_right hw (M.nn _ _)).trans ?_
    refine le_trans ?_ (M.cap.trans h.1)
    exact (single_le_sum (f:=fun b => (within μ k).w x b * M.charge x b)
      (fun _ _ => mul_nonneg ((within _ _).nn _ _) (M.nn _ _)) (mem_univ y)).trans
      (single_le_sum (f:=fun z => ∑ b, (within μ k).w z b * M.charge z b)
      (fun _ _ => sum_nonneg fun _ _ => mul_nonneg ((within _ _).nn _ _) (M.nn _ _))
        (mem_univ x))
  have hu : M.charge x y ≤ 2^(3*r) := by
    have hz := mul_le_mul (h.2 x) (h.2 y) zero_le_one (zero_le_one.trans (h.2 x))
    rw [one_mul,mul_mul_mul_comm] at hz
    refine (le_mul_of_one_le_left (M.nn x y) hz).trans ?_
    rw [mul_assoc,←pow_add]
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℝ)^(r+r))).trans_eq ?_
    rw [←pow_add,show r+r+r = 3*r by omega]
  have hq : (√|X x a-X y a|)⁻¹ ≤ 2^(3*r) :=
    (le_add_of_nonneg_left zero_le_one).trans (hi.trans hu)
  rw [inv_le_iff_one_le_mul₀ (sqrt_pos_of_pos ha)] at hq
  have ht := pow_le_pow_left₀ zero_le_one hq 2
  rw [one_pow,mul_pow,sq_sqrt ha.le,←pow_mul,mul_comm (3*r) 2,pow_mul,show (2:ℝ)^2=4 by norm_num] at ht
  exact ⟨a,ht⟩

def Occupies (X : Ω → I → ℝ) (a s : ℕ) (S : Finset ℕ) :=
  ∀ j ∈ S, ∃ x y i, 1 ≤ 4^(s+j+a)*(X x i-X y i) ∧ 4^(s+j)*(X x i-X y i) ≤ 1

namespace Atlas.Route

variable {D : Atlas Ω R I J} {s m : ℕ} (P : D.Route s m)

lemma occupies {r : ℕ} (h : Ground D.μ I r) (t : ℕ) :
    Occupies D.X (3*r) s (P.active t) := by
  intro j hj
  obtain ⟨x,y,he,hd⟩ := (mem_filter.mp hj).2
  obtain ⟨i,hi⟩ := (P.step j).move.floor h x y he hd
  have hh := (P.cell j).2.1 x y he i
  rw [amp_gap] at hi hh
  rw [←mul_assoc,←pow_add,add_comm] at hi
  rcases le_total (D.X y i) (D.X x i) with hx|hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hi hh
    exact ⟨x,y,i,hi,hh⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hy)] at hi hh
  exact ⟨y,x,i,hi,hh⟩

end Atlas.Route


end SimilarityDimension
