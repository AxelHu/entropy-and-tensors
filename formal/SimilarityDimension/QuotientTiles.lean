import SimilarityDimension.Super
import SimilarityDimension.WordList

/-! Only the vertical coordinates need to be gridded once the quotient labels are known. -/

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

open Submodule
variable (V : Submodule ℝ E) (h : D.Stable V)


open Real

abbrev Key (V : Submodule ℝ E) (n : ℕ) := (Fin n → (Vᗮ → Vᗮ)) × Label V

def qTag (h : D.Stable V) (r : ℝ) (x : W (W A m) n) : Key V n :=
  (seriesKey (D.down V h).F x, snap r (V.orthogonalProjection (D.chain x)))

omit [FiniteDimensional ℝ E] in
lemma chain_eq {x y : W (W A m) n} (he : seriesKey D.F x = seriesKey D.F y) :
    D.chain x = D.chain y := by
  have hi : ∀ u : W (W A m) n, D.chain u =
      (List.ofFn (seriesKey D.F u)).foldr (fun f z => f z) 0 := by
    intro u
    change (List.ofFn u).foldr D.F 0 = (List.ofFn ((D.F (n:=m)) ∘ u)).foldr _ _
    rw [←List.map_ofFn,List.foldr_map]
  rw [hi,he,← hi]

lemma qTag_close {x y : W (W A m) n} {r : ℝ} (he : D.qTag V h r x = D.qTag V h r y) :
    ‖D.chain x - D.chain y‖ ≤ exp (-r)*finrank ℝ V := by
  obtain ⟨hs,hb⟩ := Prod.mk.inj he
  have hy := (D.down V h).chain_eq hs
  rw [D.down_chain,D.down_chain] at hy
  have ht : D.chain x - D.chain y ∈ V := (out_zero V _).mp
    ((map_sub _ _ _).trans (sub_eq_zero.mpr hy))
  have ho := snap_le hb
  rw [←map_sub] at ho
  rw [←starProjection_eq_self_iff.mpr ht]
  exact ho

def tariff (D : SIFS A E) (V : Submodule ℝ E) : ℝ :=
  (2*(D.radius:ℝ)+3)^finrank ℝ V

lemma qTag_count (U : Finset (W (W A m) n)) {r a : ℝ} (hr : 0 ≤ r)
    (hs : ((U.image (seriesKey (D.down V h).F)).card:ℝ) ≤ exp a) :
    ((U.image (D.qTag V h r)).card:ℝ) ≤ D.tariff V * exp (a+finrank ℝ V*r) := by
  obtain ⟨S,hS,hs'⟩ := near_box (0:V) (show 0 ≤ exp r * D.radius by positivity)
  let T := U.image (seriesKey (D.down V h).F)
  have hi : U.image (D.qTag V h r) ⊆ T ×ˢ S := by
    apply image_subset_iff.mpr
    intro x hx
    refine mem_product.mpr ⟨mem_image_of_mem _ hx,hs' _ ?_⟩
    rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos r)]
    exact mul_le_mul_of_nonneg_left ((V.norm_orthogonalProjection_apply_le _).trans
      (D.chain_cap _)) (exp_pos r).le
  refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
  rw [card_product,Nat.cast_mul]
  refine (mul_le_mul hs hS (by positivity) (exp_pos _).le).trans ?_
  rw [exp_add,exp_nat_mul,tariff,mul_left_comm _ (exp a),←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [one_le_exp hr]) _) (exp_pos _).le


end SIFS

end SimilarityDimension
