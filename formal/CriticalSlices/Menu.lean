import CriticalSlices.Angles

/-! Uniform prices for the guard choice. Constants may depend on the
direction, but the exponent saved depends only on the ambient dimension. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {A B : Type u} [Fintype A] [Fintype B] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {D : SIFS A E} {V S : Submodule ℝ E} {d δ η t R C : ℝ}

def aperture (D : SIFS A E) := 2*(D.radius:ℝ)+1

structure Menu (D : SIFS A E) (V S : Submodule ℝ E) where
  H : Finset (List A)
  R : ℝ
  C : ℝ
  large : 1 ≤ C
  cover : Crowd.{v,u} E R C
  big : finrank ℝ S*aperture D ≤ R
  split : ∀ g ∈ D.K, Frames S (fun w : H => turn V (g * D.rot w)) (aperture D) R

theorem menu_for (D : SIFS A E) {z : E} (hz : ‖z‖ = 1) :
    Nonempty (Menu D (ℝ ∙ z) (sweep D z)) := by
  obtain ⟨H,R,hR,h⟩ := frames_for D hz (show 0 < aperture D by unfold aperture;positivity)
  obtain ⟨C,hC,hc⟩ := crowd.{u,v} E R
  exact ⟨⟨H,R,C,hC,hc,hR,h⟩⟩

namespace Menu
variable (l : Menu D V S) (p : Pack D B)

def base (p : Pack D B) (x : B) := center D (p.word x)

lemma cost (hs : p.Slim S (finrank ℝ S-δ/2)) (x : B) :
    ((tube (base p) S (finrank ℝ S*aperture D) univ x).card:ℝ) ≤
      l.C*Real.exp ((finrank ℝ S-δ/2)*p.length) := by
  refine l.cover (fun y => shadow S (base p y)) _ (shadow S (base p x)) _
    (Real.exp_pos _).le ?_ ?_
  · intro y hy
    rw [←map_sub]
    exact (mem_filter.mp hy).2.trans l.big
  · intro a _ ha
    rcases a.eq_empty_or_nonempty with he | ⟨w,hw⟩
    · simpa [he] using (Real.exp_pos ((finrank ℝ S-δ/2)*p.length)).le
    refine hs.1 w a (fun y hy => ?_)
    by_contra hn
    have h₁ : 1 < (gap D:ℝ) := by
      apply lt_of_le_of_lt _ (gap_gt D)
      exact le_add_of_nonneg_left (by positivity)
    exact (h₁.trans (hs.2 y w hn)).not_ge (ha y hy w hw)

omit [Fintype B] in
lemma beat (h : η*(2*finrank ℝ S+1) < δ/2) (hc : l.C ≤ Real.exp (η*p.length)) :
    l.C*Real.exp ((finrank ℝ S-δ/2)*p.length) <
      (Real.exp ((1-η)*p.length)/l.C)^(finrank ℝ S) := by
  have hp : 0 < l.C := zero_lt_one.trans_le l.large
  apply lt_of_lt_of_le _ (pow_le_pow_left₀
    (show 0 ≤ Real.exp ((1-η)*p.length)/Real.exp (η*p.length) by positivity)
    (div_le_div_of_nonneg_left (Real.exp_pos _).le hp hc) _)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
  rw [←Real.exp_add,←Real.exp_sub,←Real.exp_nat_mul,Real.exp_lt_exp]
  linarith only [mul_lt_mul_of_pos_right h p.length_pos]

lemma choose [Nonempty B] (hs : p.Slim S (finrank ℝ S-δ/2))
    (h : η*(2*finrank ℝ S+1) < δ/2) (hc : l.C ≤ Real.exp (η*p.length))
    (g : Spin E) (hg : g ∈ D.K) :
    ∃ w ∈ l.H, ∃ a : Finset B,
      (Fintype.card B:ℝ)/((finrank ℝ S:ℝ)+1) ≤ a.card ∧
      Narrow (base p) (turn V (g * D.rot w)) (aperture D)
        (Real.exp ((1-η)*p.length)) a := by
  have hp : 0 < l.C := zero_lt_one.trans_le l.large
  have hf (x y) (hne : x ≠ y) : 1 < ‖base p x - base p y‖ :=
    lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) ((gap_gt D).trans (p.far x y hne))
  obtain ⟨w,a,_,ha,hb⟩ := (l.split g hg).prune l.cover hp hf
    (Real.exp_pos ((1-η)*p.length)) univ univ_nonempty
    (fun x _ => (l.cost p hs x).trans_lt (l.beat p h hc))
  rw [card_univ] at ha
  exact ⟨w,w.property,a,ha,hb⟩

end Menu
end FixedSlices
