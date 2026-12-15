import DiagonalDimension.Bands

/-! Freeze one deterministic family of disjoint slots; exceptional words need not be discarded. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

lemma mass_indicator {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ : Law Ω) (T : Finset Ω) :
    μ.mass T = mean μ (fun x => if x ∈ T then 1 else 0) := by
  simp [mean,mass,mul_ite]

lemma heavy_slice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : Law Ω) (ν : Law Γ) (s : Finset (Ω × Γ)) :
    ∃ x, (indep μ ν).mass s ≤ ν.mass (univ.filter fun y => (x,y) ∈ s) := by
  let f x := mean ν (fun y => if (x,y) ∈ s then 1 else 0)
  have hn : (univ : Finset Ω).Nonempty := by
    by_contra! h
    have := μ.total
    rw [h,sum_empty] at this
    norm_num at this
  obtain ⟨x,_,hx⟩ := exists_max_image univ f hn
  refine ⟨x,?_⟩
  rw [mass_indicator,mass_indicator]
  refine (mean_indep μ ν (fun x y => if (x,y) ∈ s then 1 else 0)).le.trans ?_
  simp only [mem_filter,mem_univ,true_and]
  exact (mean_mono μ fun y => hx y (mem_univ _)).trans_eq (mean_const μ _)

/-- No extra duration cutoffs or probabilistic quality hypotheses are encoded here. -/
structure Bundle (t : ℕ) (J : Type*) where
  a : J → ℕ
  n : J → ℕ
  fit : ∀ j, n j + a j ≤ t
  apart : ∀ i j, i ≠ j → Disjoint (sites t (a i) (n i)) (sites t (a j) (n j))

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] {t : ℕ}

namespace DIFS
variable (D : DIFS A I) (S : Finset I) (ε : ℝ) (B : Bundle t J)

def weight (x : W A t) (i : J) :=
  ε^2 * D.charge S ε (B.a i) (B.n i) x

def heavy : Finset (W A t) := univ.filter fun x => 1 ≤ ∑ i, D.weight S ε B x i

omit [Fintype J] in
lemma weight_nn (x : W A t) (i : J) : 0 ≤ D.weight S ε B x i :=
  mul_nonneg (sq_nonneg _) (D.score_nn S ε _ _)

omit [Fintype J] in
lemma weight_small (hε : ε^2 * (Fintype.card I:ℝ) ≤ 1) (x : W A t) (i : J) :
    D.weight S ε B x i ≤ 1 :=
  (mul_le_mul_of_nonneg_left (D.score_le S ε _ _) (sq_nonneg ε)).trans hε


end DIFS

variable {R : Type*}

lemma success_total (s : Finset R) (g : R → ℝ) (h : ∀ i, 0 ≤ g i)
    (hp : packet g s ⊆ s ∧ qualifies g (packet g s)) :
    1 ≤ ∑ i : s, g i.val := by
  have he := hp.2.1.trans (sum_le_sum_of_subset_of_nonneg hp.1 (fun i _ _ => h i))
  rw [←sum_attach] at he
  exact he

def collection {k t : ℕ} {m n a : Fin k → ℕ} (ho : ordered m n a)
    (ht : ∀ i, ends (a i) (m i) (n i) ≤ t) (s : Schedule m n) :
    Bundle t ↥(DiagonalOverlap.tests m n s) where
  a j := a j.val.1 + age j.val.2
  n j := n j.val.1
  fit j := by
    have := ht j.val.1
    have := age_lt j.val.2
    unfold ends at *
    omega
  apart i j hij := separated_tests clock a ho s i.val i.property j.val j.property
    (fun e => hij (Subtype.ext e))

end DiagonalDimension
