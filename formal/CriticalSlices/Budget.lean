import CriticalSlices.Cutoff
import FixedSlices.PackNear
import FixedSlices.Flag

/-! Passing to uniform separated subfamilies turns a projection entropy
bound into a bound on all families with a cap on multiplicities. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {D : SIFS A E} {d : ℝ} {V : Space E}
namespace Pack
variable [Nonempty B] (p : Pack D B) {n : ℕ}

def shade (V : Space E) (x : B) := view D V (p.word x)

lemma project_read (h : ∀ x, (p.word x).length = n) :
    (p.even h).read D V = (uniform B).H (p.shade V) := by
  have eq : (fun x => D.rat (p.word x)) = fun _ => p.r := funext p.ratio
  change CE (uniform B) (fun x => D.rat (p.word x)) (p.shade V) = _
  rw [CE,eq,H_const,sub_zero]
  apply H_congr
  intro x y
  exact ⟨fun e => (Prod.mk.inj e).2,fun e => Prod.ext rfl e⟩

lemma scarce_card (b : ℝ)
    (hs : ∀ x : B, ∀ s : Finset B, (∀ y ∈ s, p.shade V y = p.shade V x) →
      (s.card:ℝ) ≤ Real.exp b) :
    Real.log (Fintype.card B) ≤ (uniform B).H (p.shade V) + b := by
  have hu := Buckets.by_card (p.shade V) id (uniform B) (fun _ => b)
    (fun x s h _ => hs x s h)
  have he : (uniform B).H (finer (p.shade V) id) = (uniform B).H id :=
    (uniform B).H_congr (fun x y => ⟨fun e => (Prod.mk.inj e).2,
      fun e => congrArg _ (show x = y from e)⟩)
  rw [CE,he,uniform_H,mean_const] at hu
  linarith only [hu]

end Pack

lemma Flat.budget (h : Flat D d V) (hv : D.Stable V) (hd : 0 ≤ d)
    (hs : d*D.chi < D.μ.H id) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ {B : Type u} [Fintype B] [Nonempty B] (p : Pack D B)
      {n : ℕ}, (∀ x, (p.word x).length = n) → D.toll ≤ ε/3*p.length →
      (∀ x : B, ∀ s : Finset B, (∀ y ∈ s, p.shade V y = p.shade V x) →
        (s.card:ℝ) ≤ Real.exp ((finrank ℝ V-ε)*p.length)) →
      Real.log (Fintype.card B) ≤ (d-u)*p.length := by
  obtain ⟨u,hu,hh⟩ := h.cutoff hv hd hs (ε/3) (by positivity)
  refine ⟨min u (ε/3),by positivity,?_⟩
  intro B ft ne p n hn ht hc
  by_contra! hq
  have hf : (d-u)*p.length < Real.log (Fintype.card B) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_left _ _) _) p.length_pos.le) hq
  have hg := hh (p.even hn) (p.even_code hn)
  rw [Block.dur_eq _ _ (p.even_code hn),p.even_sys,p.time,p.dim,p.even_credit,
    lt_div_iff₀ p.length_pos,p.project_read] at hg
  have he := mul_le_mul_of_nonneg_right (min_le_right u (ε/3)) p.length_pos.le
  linarith only [hg hf hf,hq,he,p.scarce_card _ hc,ht]

end FixedSlices
