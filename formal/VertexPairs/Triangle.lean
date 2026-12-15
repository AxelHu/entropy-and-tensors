import VertexPairs.Distances
import VertexPairs.Perturb
import VertexPairs.Rows

/-! A 54-site planar instance using three vertices and three arc midpoints. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace VertexPairs
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq I]
  {v : I → E} {z : ℝ}
set_option maxHeartbeats 1400000

namespace Triangle
abbrev J := Fin 3
abbrev X := J × Fin 18
def q : ℝ := Real.sqrt 3 - 1
def y (u : J → E) (i : J) := (-q) • u i
def p (u : J → E) (k : X) := if k.2 = 0 then y u k.1 else u k.1

lemma q_bounds : 73205/100000 ≤ q ∧ q ≤ 73205081/100000000 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold q
  constructor <;> nlinarith [Real.sqrt_nonneg (3:ℝ)]

variable {u : J → E}

lemma yd (g : Gram u (1/3)) (i j : J) :
    dist (y u i) (y u j) = q*(1-hit i j) := by
  unfold y
  rw [dist_smul₀, Real.norm_eq_abs, abs_neg,abs_of_nonneg (show 0 ≤ q by linarith [q_bounds.1])]
  congr 1;linarith [g.vv i j]

def k : ℝ := 517638/1000000

lemma cross (g : Gram u (1/3)) (i j : J) :
    k + (1-k)*hit i j ≤ dist (y u i) (u j) ∧ dist (y u i) (u j) ≤ 1 := by
  have e : dist (y u i) (u j)^2 = 1 - q + q * hit i j := by
    rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    unfold y
    simp only [real_inner_smul_left,real_inner_smul_right,g _ _,hit_self]
    unfold q
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold k
  obtain ⟨lo,hi⟩ := q_bounds
  have hn : 0 ≤ dist (y u i) (u j) := dist_nonneg
  by_cases h : i=j
  · rw [h] at hn
    rw [h,hit_self] at e ⊢
    constructor <;> nlinarith
  rw [show hit i j = 0 from if_neg h] at e ⊢
  constructor <;> nlinarith

lemma row (u : J → E) (f : E → ℝ) :
    (∑ x, f (p u x)) = 17*(∑ i, f (u i)) + ∑ i, f (y u i) := by
  have h (i : J) (j : Fin 18) : f (p u (i,j)) =
      f (u i) + if j = 0 then f (y u i) - f (u i) else 0 := by
    by_cases hj : j=0 <;> simp [p,hj]
  simp only [X,Fintype.sum_prod_type,h,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true,sum_sub_distrib,← mul_sum]
  ring

lemma row_sum (g : Gram u (1/3)) (z : X) :
    27*(1334639/1000000) < ∑ i, dist (p u i) (p u z) := by
  have vx (j : J) : ∑ i, dist (u i) (u j) = 2 := by
    have hv (i : J) : dist (u i) (u j) = 1-hit i j := by linarith [g.vv i j]
    simp [hv,sum_sub_distrib,sum_hit',J];norm_num
  have vy (j : J) : 1+2*k ≤ ∑ i, dist (u i) (y u j) := by
    refine le_trans ?_ (sum_le_sum (f:=fun i => k+(1-k)*hit j i) (fun i _ => ?_))
    · simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_hit,J,
        Fintype.card_fin];ring_nf;exact le_rfl
    rw [dist_comm];exact (cross g j i).1
  have yv (j : J) : 1+2*k ≤ ∑ i, dist (y u i) (u j) := by
    refine le_trans ?_ (sum_le_sum (f:=fun i => k+(1-k)*hit i j) (fun i _ => (cross g i j).1))
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_hit',J,
      Fintype.card_fin];ring_nf;exact le_rfl
  have yy (j : J) : ∑ i, dist (y u i) (y u j) = 2*q := by
    simp only [yd g,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_hit',J,
      Fintype.card_fin];ring
  rw [row u (fun a => dist a (p u z))]
  unfold p
  split
  · rw [yy]
    specialize vy z.1
    unfold k at vy
    linarith [q_bounds.1]
  rw [vx]
  specialize yv z.1
  unfold k at yv
  linarith

lemma diameter (g : Gram u (1/3)) (c e : X) : dist (p u c) (p u e) ≤ 1 := by
  have hp : 0 ≤ hit c.1 e.1 := by unfold hit;split <;> norm_num
  obtain ⟨lo,hi⟩ := q_bounds
  unfold p
  split
  · split
    · rw [yd g];nlinarith
    exact (cross g _ _).2
  split
  · rw [dist_comm];exact (cross g _ _).2
  linarith [g.vv c.1 e.1]

theorem planar (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2) :
    ∃ P : Fin 54 → E, Function.Injective P ∧
      ∀ c (σ : Fin 54 → Fin 54),
      (1334639/1000000:ℝ) * (∑ i, dist (P i) (P (σ i))) <
         2 * (∑ i, dist (P i) (P c)) := by
  haveI : Nontrivial E := (Module.finrank_pos_iff_of_free ℝ E).mp (by omega)
  obtain ⟨u,hu⟩ := simplex E hd
  have g : Gram u (1/3) := by intro i j;rw [hu];norm_num
  have h (c : X) (σ : X → X) :
      (1334639/1000000:ℝ) * (∑ i, dist (p u i) (p u (σ i))) <
         2 * (∑ i, dist (p u i) (p u c)) := by
    have hsum := sum_le_sum (s:=univ) (fun i _ => diameter g i (σ i))
    have hcard : (∑ _i : X, (1:ℝ)) = 54 := by simp [X,J]
    rw [hcard] at hsum
    linarith [row_sum g c]
  obtain ⟨P,hi,hp⟩ := perturb (p u) h
  let e := ((Fintype.equivFin X).trans (finCongr (show Fintype.card X = 54 by decide))).symm
  refine ⟨P ∘ e,hi.comp e.injective,fun c σ => ?_⟩
  have hq := hp (e c) (e ∘ σ ∘ e.symm)
  rw [← e.sum_comp (fun i => dist (P i) (P ((e ∘ σ ∘ e.symm) i))),
      ← e.sum_comp (fun i => dist (P i) (P (e c)))] at hq
  simpa [Function.comp_def] using hq

end Triangle
end VertexPairs
