import SimilarityDimension.Lines

/-! Short profitable blocks for all unit directions, uniformly bounded in length. -/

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

def near (n : ℕ) (u : E) := ⋂ w : W A n,
  {v : E | ‖approxShadow u (D.P w) - approxShadow v (D.P w)‖ < 1}

omit [FiniteDimensional ℝ E] in
lemma near_open (n : ℕ) (u : E) : IsOpen (D.near n u) :=
  isOpen_iInter_of_finite fun w => isOpen_lt
    ((continuous_const.sub (approx_continuous (D.P w))).norm) continuous_const

omit [FiniteDimensional ℝ E] in
lemma near_self (n : ℕ) (u : E) : u ∈ D.near n u := by simp [near]

def nearCost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  cellFee E (finrank ℝ E + 2)

lemma near_compare (n : ℕ) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : v ∈ D.near n u) :
    D.proj (line u) n ≤ D.proj (line v) n + nearCost E := by
  have hh (x : W A n) : ‖shadow (line u) (D.P x) - shadow (line v) (D.P x)‖ < 1 := by
    rw [line_shadow hu,line_shadow hv]
    exact Set.mem_iInter.mp he x
  refine CE_upper _ _ _ _ ?_
  refine reading_fee _ _ (fun w => shadow (line u) (D.P w))
    (R := finrank ℝ E + 2) fun x y e => ?_
  let a := shadow (line u) (D.P y)
  let b := shadow (line v) (D.P y)
  let c := shadow (line v) (D.P x)
  let d := shadow (line u) (D.P x)
  have h₁ := dist_triangle a b d
  have h₂ := dist_triangle b c d
  rw [dist_comm c d] at h₂
  simp only [a,b,c,d,dist_eq_norm] at h₁ h₂
  push_cast
  linarith [hh x,hh y,bucket_bound e]

theorem short_gain (hs : D.Strict) :
    ∃ N : ℕ, ∀ v : E, ‖v‖ = 1 → ∃ n : ℕ, 0 < n ∧ n ≤ N ∧
      n * (D.s - D.chi) + D.toll + 1 < D.proj (line v) n := by
  have hh (v : Sphere E) : ∃ n : ℕ, n * (D.s - D.chi) +
      (D.toll + 1 + nearCost E) < D.proj (line (v:E)) n := by
    simpa only [line_rank (unit_norm v),Nat.cast_one,one_mul] using
      D.proj_gain _ hs (line_ne (unit_norm v)) (D.toll + 1 + nearCost E)
  choose m hm using hh
  let C (v : Sphere E) := D.near (m v) (v:E)
  have hc : Sphere E ⊆ ⋃ v, C v := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,D.near_self _ _⟩
  obtain ⟨t,ht⟩ := (isCompact_sphere (0:E) 1).elim_finite_subcover C
    (fun v => D.near_open _ _) hc
  refine ⟨t.sup m, fun v hv => ?_⟩
  obtain ⟨u,hu,he⟩ := Set.mem_iUnion₂.mp (ht (by simp [hv] : v ∈ Sphere E))
  have hi := D.near_compare (m u) (unit_norm u) hv he
  refine ⟨m u,?_,le_sup hu,by linarith [hm u]⟩
  by_contra! hn
  have hmn : m u = 0 := Nat.eq_zero_of_le_zero hn
  have hr := hm u
  rw [hmn,Nat.cast_zero,zero_mul] at hr
  have hp := D.proj_cap (line (u:E)) 0
  rw [Nat.cast_zero,zero_mul] at hp
  have hn' : 0 ≤ nearCost E := cellFee_nn _
  linarith [D.toll_nn]

end SIFS

end SimilarityDimension
