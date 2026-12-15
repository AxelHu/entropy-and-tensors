import DiagonalDimension.LawMap

/-! Finite observations with refining labels, full support and bounded branching. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

structure Tree (Ω K : Type*) [Fintype Ω] where
  μ : Law Ω
  pos : ∀ x, 0 < μ.p x
  key : ℕ → Ω → K
  refines : ∀ i j, i ≤ j → ∀ x y, key j x = key j y → key i x = key i y
  b : ℕ
  arity : ∀ i x, ((cell (key i) x).image (key (i+1))).card ≤ b

def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma bit_yes {P : Prop} (h : P) : bit P = 1 := if_pos h
@[simp] lemma bit_no {P : Prop} (h : ¬ P) : bit P = 0 := if_neg h
lemma bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> simp
lemma bit_cap (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> simp

namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

def cond (i : ℕ) (x : Ω) := post T.μ (T.key i) x
abbrev avg (i : ℕ) (x : Ω) := mean (T.cond i x)
def chance (i : ℕ) (x : Ω) (P : Ω → Prop) := T.avg i x fun y => bit (P y)

lemma stable {i : ℕ} {x y : Ω} (h : T.key i x = T.key i y) : T.cond i x = T.cond i y :=
  post_eq T.μ (T.key i) h

lemma supp {i : ℕ} {x y : Ω} : 0 < (T.cond i x).p y ↔ T.key i y = T.key i x :=
  (post_pos T.μ (T.key i) (T.pos x)).trans (and_iff_right (T.pos y))

lemma avg_eq (i : ℕ) (x : Ω) {f g : Ω → ℝ}
    (h : ∀ y, T.key i y = T.key i x → f y = g y) : T.avg i x f = T.avg i x g :=
  mean_eq _ fun y hy => h y (T.supp.mp hy)

lemma avg_le (i : ℕ) (x : Ω) {f g : Ω → ℝ}
    (h : ∀ y, T.key i y = T.key i x → f y ≤ g y) : T.avg i x f ≤ T.avg i x g :=
  mean_le _ fun y hy => h y (T.supp.mp hy)

lemma avg_const (i : ℕ) (x : Ω) {f : Ω → ℝ} {c : ℝ}
    (h : ∀ y, T.key i y = T.key i x → f y = c) : T.avg i x f = c :=
  (T.avg_eq i x (g := fun _ => c) h).trans (mean_const _ _)

lemma chance_nn (i : ℕ) (x : Ω) (P : Ω → Prop) : 0 ≤ T.chance i x P :=
  mean_nn _ fun _ => bit_nn _

lemma chance_cap (i : ℕ) (x : Ω) (P : Ω → Prop) : T.chance i x P ≤ 1 :=
  (mean_mono _ fun y => bit_cap (P y)).trans_eq (mean_const _ _)

lemma tot (i : ℕ) (f : Ω → ℝ) : mean T.μ (fun x => T.avg i x f) = mean T.μ f :=
  disintegrate T.μ (T.key i) f

lemma tower {i j : ℕ} (h : i ≤ j) (x : Ω) (f : Ω → ℝ) :
    T.avg i x (fun y => T.avg j y f) = T.avg i x f := by
  refine Eq.trans ?_ (disintegrate (T.cond i x) (T.key j) f)
  refine T.avg_eq i x fun y hy => ?_
  have hp := T.supp.mpr hy
  have he : ∀ z, (T.cond j y).p z = (post (T.cond i x) (T.key j) y).p z := by
    intro z
    have hh : ∀ z ∈ cell (T.key j) y, T.key i z = T.key i x :=
      fun z hz => (T.refines i j h z y (mem_cell.mp hz)).trans hy
    have hm : (T.cond i x).mass (cell (T.key j) y) =
        T.μ.mass (cell (T.key j) y) / T.μ.mass (cell (T.key i) x) := by
      rw [mass, mass, div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun z hz => by
        rw [cond,post_p _ _ (T.pos x), if_pos (hh z hz), div_eq_mul_inv]
    rw [post_p _ _ hp,hm]
    change (post T.μ (T.key j) y).p z = _
    rw [post_p _ _ (T.pos y)]
    by_cases hz : T.key j z = T.key j y
    · rw [if_pos hz,if_pos hz,cond,post_p _ _ (T.pos x),if_pos (hh z (mem_cell.mpr hz))]
      exact (div_div_div_cancel_right₀ ((T.pos x).trans_le
        (T.μ.self_le (T.key i) x)).ne' _ _).symm
    rw [if_neg hz, if_neg hz]
  simp only [avg,mean,he]


end Tree

end SimilarityOverlap
