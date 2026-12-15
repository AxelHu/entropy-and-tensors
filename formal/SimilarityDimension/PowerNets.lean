import SimilarityDimension.Seed
import SimilarityDimension.Refine

/-! Power-saving mesh at arbitrarily small polynomial word cost from one fixed block. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open scoped commutatorElement
open Metric Filter Topology


variable (U : Hub D.K)

theorem seed_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : ℕ) (B : ℝ), 0 < b ∧ 0 < B ∧ Net U.H (D.moves b) B δ := by
  let F (v : D.seeded U.H) := ball (v.val) δ
  have hc : (U.H : Set (Spin E)) ⊆ ⋃ v, F v := by
    intro x hx
    obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp
      (show x ∈ closure (D.seeded U.H : Set (Spin E)) from D.seed_dense U hx) δ hδ
    exact Set.mem_iUnion.mpr ⟨⟨u,hu⟩,mem_ball.mpr hd⟩
  obtain ⟨t,ht⟩ := U.h_closed.isCompact.elim_finite_subcover F (fun _ => isOpen_ball) hc
  choose b C hC hp using fun v : D.seeded U.H => v.property.2
  refine ⟨t.sup b+1,(∑ v ∈ t, C v)+1,Nat.succ_pos _,by
    have : 0 ≤ ∑ v ∈ t, C v := sum_nonneg fun i _ => hC i
    linarith,fun x hx => ?_⟩
  obtain ⟨v,hv,hd⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine ⟨_,v.property.1,((hp v).more (D.moves_mono
    ((le_sup (f:=b) hv).trans (Nat.le_succ _)))).le ?_,?_⟩
  · exact (single_le_sum (f:=C) (fun i _ => hC i) hv).trans (le_add_of_nonneg_right zero_le_one)
  rw [dist_comm];exact (mem_ball.mp hd).le

open Real

theorem power_net {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ (b : ℕ) (B : ℝ), 0 < b ∧ 0 < B ∧ ∀ t : ℝ, 0 ≤ t →
      Net U.H (D.moves b) (B*exp (η*t)) (exp (-(R*t))) := by
  let M := 4*opRank E+1
  have hm : 0 < M := by have := opRank_nn (E:=E);unfold M;positivity
  let s := η/M
  have hs : 0 < s := by unfold s;positivity
  obtain ⟨a,ha,hle,hnet⟩ := iterate_net U.heart U.h_closed (show 0 < R/s by positivity)
  obtain ⟨b,B,hb,hB,hn⟩ := D.seed_net U ha
  refine ⟨b,B*exp M,hb,by positivity,fun t ht x hx => ?_⟩
  have hi := hnet _ _ hB.le hn
  let k := ⌈s*t⌉₊
  obtain ⟨y,hy,hp,hd⟩ := hi k _ hx
  change Price _ (M^k*B) y at hp
  refine ⟨y,hy,hp.le ?_,hd.trans ?_⟩
  · rw [mul_comm _ B,mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ hB.le
    refine (pow_le_pow_left₀ hm.le ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp M)) k).trans ?_
    rw [←Real.exp_nat_mul,exp_le_exp]
    have hh : (k:ℝ) < s*t+1 := Nat.ceil_lt_add_one (by positivity)
    have he : M*s=η := by unfold s;field_simp
    linarith only [mul_lt_mul_of_pos_left hh hm,congrArg (·*t) he]
  refine (mul_le_of_le_one_left (exp_pos _).le hle).trans (exp_le_exp.mpr ?_)
  rw [neg_le_neg_iff]
  convert mul_le_mul_of_nonneg_left (Nat.le_ceil (s*t)) (by positivity : 0 ≤ R/s) using 1
  field_simp

end SIFS

end SimilarityDimension
