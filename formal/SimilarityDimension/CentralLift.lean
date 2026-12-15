import SimilarityDimension.Derived

/-! A central tangent of a normal subgroup centralizes the entire tangent algebra. The argument uses only bounded powers. -/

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

def stillGroup (Y : Op E) : Subgroup (Spin E) where
  carrier := {g | twirl g Y = Y}
  one_mem' := twirl_one _
  mul_mem' := fun {g h} hg hh => by
    change twirl (g*h) Y = Y
    rw [twirl_mul,show twirl h Y = Y from hh]
    exact hg
  inv_mem' := fun {g} hg => by
    have hi := twirl_mul g⁻¹ g Y
    rw [inv_mul_cancel,twirl_one,show twirl g Y = Y from hg] at hi
    exact hi.symm

omit [FiniteDimensional ℝ E] in
lemma no_drift {g : Spin E} (he : twirl g (twirl g X-X)=twirl g X-X) : twirl g X = X := by
  let Z := twirl g X-X
  have hp (n : ℕ) : twirl (g^n) X = X+n • Z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',twirl_mul,ih,map_add,map_nsmul,show twirl g Z = Z from he,add_smul,one_smul]
      unfold Z
      abel
  by_contra h
  have hz : 0 < ‖Z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := exists_nat_gt ((‖X‖+‖X‖)/‖Z‖)
  have hl : ‖twirl (g^n) X-X‖ ≤ ‖X‖+‖X‖ :=
    (norm_sub_le _ _).trans_eq (by rw [LinearIsometry.norm_map])
  rw [hp,add_sub_cancel_left,←Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hl
  exact (not_lt.mpr hl) ((div_lt_iff₀ hz).mp hn)

lemma central_lift (hc : IsClosed (H : Set (Spin E))) (hn : InvariantUnder K H)
    (hy : Jet H Y) (hf : Central H Y) : Central K Y := by
  intro X hx
  have jt : Jet (stillGroup X) Y := by
    apply jet_of_curve (C:=‖Y‖^2)
    intro t ht _
    obtain ⟨g,hg,he,hg'⟩ := hy.path hc ht
    refine ⟨g,?_,he.trans_eq (by ring)⟩
    have hs : Jet H (twirl g X-X) := by
      refine hx.difference (fun u hu => ?_)
      rw [mul_assoc,mul_assoc]
      exact H.mul_mem hg (hn u hu g⁻¹ (H.inv_mem hg))
    exact no_drift ((twirl_fixed _ _).mpr (hg' _ (hf _ hs).symm))
  have ht : Central (stillGroup X) X :=
    central_of_small zero_lt_one fun _ hg _ => hg
  exact (ht _ jt).symm

end SimilarityDimension
