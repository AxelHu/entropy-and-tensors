import SimilarityDimension.General

/-! Quotient entropy expressed with only the original affine maps and equality modulo a linear subspace. -/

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

open Filter Topology

def preserves (V : Submodule ℝ E) := ∀ (a : A) (x : E), x ∈ V → D.U a x ∈ V

theorem stable_iff (V : Submodule ℝ E) : D.Stable V ↔ D.preserves V := by
  constructor
  · intro h a x hx
    exact (turn_mem V _).mp ((D.one_turn V h a).symm ▸ hx)
  intro h n w
  rw [O]
  generalize List.ofFn w = u
  induction u with
  | nil => exact turn_one _
  | cons a u ih =>
    have hh : V = turn V (D.U a) :=
      Submodule.eq_of_le_of_finrank_le (fun x hx => h a x hx) (turn_dim V (D.U a)).le
    rw [rot,turn_mul,←hh,ih]

variable (V : Submodule ℝ E) (h : D.Stable V)

def cosetH (n : ℕ) :=
  -∑ w : Fin n → A, (∏ i, D.μ.p (w i)) *
    Real.log (∑ v ∈ univ.filter (fun v : Fin n → A => ∀ x : E,
      (List.ofFn v).foldr D.letter x - (List.ofFn w).foldr D.letter x ∈ V),
      ∏ i, D.μ.p (v i))

omit [FiniteDimensional ℝ E] in
lemma eval_word (w : W A n) (x : E) : (List.ofFn w).foldr D.letter x = D.F w x :=
  D.act _ _

theorem same_coset (w v : W A n) :
    (D.down V h).F v = (D.down V h).F w ↔
    ∀ x : E, (List.ofFn v).foldr D.letter x - (List.ofFn w).foldr D.letter x ∈ V := by
  simp only [eval_word,←out_zero,map_sub,←D.down_F V h,sub_eq_zero]
  constructor
  · intro he x
    rw [he]
  intro he
  funext x
  simpa only [out_val] using he x

lemma coset_entropy (n : ℕ) : D.cosetH V n = (D.down V h).exactH n := by
  rw [cosetH,exactH,H]
  simp only [mass,cell,D.same_coset V h]
  rfl

include h in
theorem coset_rate : Tendsto (fun n : ℕ => D.cosetH V n/n) atTop (𝓝 (D.down V h).rate) := by
  simp_rw [D.coset_entropy V h]
  exact (D.down V h).exact_limit

def ScoresExplicit :=
  {d : ℝ | ∃ (V : Submodule ℝ E) (r : ℝ), D.preserves V ∧
     Tendsto (fun n : ℕ => D.cosetH V n/n) atTop (𝓝 r) ∧ d = finrank ℝ V+r/D.chi}

theorem scores_eq : D.ScoresExplicit = D.Scores := by
  ext d
  constructor
  · rintro ⟨W,r,hW,hr,hd⟩
    have hw := (D.stable_iff _).mpr hW
    exact ⟨W,hw,by rwa [tendsto_nhds_unique hr (D.coset_rate W hw)] at hd⟩
  rintro ⟨W,hw,rfl⟩
  exact ⟨W,_,(D.stable_iff _).mp hw,D.coset_rate W hw,rfl⟩

end SIFS

end SimilarityDimension
