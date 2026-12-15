import SimilarityDimension.Correction

/-! Uniform geometric improvements with bounded cost: a first-order substitute for Solovay--Kitaev. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open scoped commutatorElement
variable {δ C b : ℝ} {u v g h : Spin E} {S : Set (Spin E)}


theorem Heart.refine (hh : Heart H) (hc : IsClosed (H : Set (Spin E))) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
    ∀ (S : Set (Spin E)) (b δ : ℝ), 0 ≤ b → 0 ≤ δ → δ ≤ a → Net H S b δ →
      Net H S ((4*opRank E+1)*b) (r*δ) := by
  let s := r/(3*opRank E+2)
  have hp := opRank_nn (E:=E)
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨ι,hi,g,C,hf,hC,hg,ht⟩ := hh.shear hc hs
  obtain ⟨a,ha,hh'⟩ := short_directions H hs
  have hu := secondConst_nn hC
  refine ⟨min 1 (min a (min (s/(secondConst C+1)) (s/((opRank E*(3*s+2*C))^2+1)))),
    by positivity,min_le_left _ _,fun S b δ hb _ hle hn x hx => ?_⟩
  rw [le_min_iff,le_min_iff,le_min_iff] at hle
  obtain ⟨v,hv,hp',hv'⟩ := hn _ hx
  have hd : ‖depart (x*v⁻¹)‖ ≤ δ := by
    rw [depart_norm,←spin_dist_right v,mul_assoc,inv_mul_cancel,mul_one,one_mul,dist_comm]
    exact hv'
  obtain ⟨u,hu,hq,he⟩ := hn.correct_direction hc hb hs hC hle.1 hle.2.2.1 hle.2.2.2 hd
    (hh' _ (H.mul_mem hx (H.inv_mem hv)) (hd.trans hle.2.1)) hf g hg ht
  rw [show (3*opRank E+2)*s=r by unfold s; field_simp] at he
  rw [show (4*opRank E+1)*b=4*opRank E*b+b by ring]
  exact ⟨u*v,H.mul_mem hu hv,net_correct hq hp' he⟩

open Real

lemma iterate_net (hh : Heart H) (hc : IsClosed (H : Set (Spin E))) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ (S : Set (Spin E)) (b : ℝ), 0 ≤ b → Net H S b a →
      ∀ k : ℕ, Net H S ((4*opRank E+1)^k*b) (a*exp (-(r*k))) := by
  obtain ⟨a,ha,hle,hn⟩ := hh.refine hc (exp_pos (-r))
  refine ⟨a,ha,hle,fun S b hb h k => ?_⟩
  have hp := opRank_nn (E:=E)
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have he := hn _ _ _ (by positivity) (by positivity)
      (mul_le_of_le_one_right ha.le (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))) ih
    rw [pow_succ',mul_assoc,Nat.cast_succ,mul_add,mul_one,neg_add,exp_add,
      mul_comm _ (exp (-r)),←mul_assoc a (exp (-r)), mul_comm a (exp (-r)),mul_assoc (exp (-r))]
    exact he

end SimilarityDimension
