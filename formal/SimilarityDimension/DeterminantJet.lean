import SimilarityDimension.Secants
import Mathlib.Analysis.Matrix.Spectrum

/-! A tangent of determinant-one matrices can never be a nonzero scalar. Elementary first-order comparison with scalar matrices. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t f g u v : ℕ → ℂ} {x y : ℂ}

def Agree (t f g : ℕ → ℂ) (x : ℂ) :=
  Tendsto f atTop (𝓝 x) ∧ Tendsto g atTop (𝓝 x) ∧
  ∃ d : ℕ → ℂ, Tendsto d atTop (𝓝 0) ∧ ∀ n, f n-g n=t n*d n

lemma Agree.fixed (t : ℕ → ℂ) (z : ℂ) :
    Agree t (fun _ => z) (fun _ => z) z :=
  ⟨tendsto_const_nhds,tendsto_const_nhds,fun _ => 0,tendsto_const_nhds,by simp⟩

lemma Agree.mul (hf : Agree t f g x) (hu : Agree t u v y) :
    Agree t (fun n => f n * u n) (fun n => g n * v n) (x*y) := by
  obtain ⟨h1,h2,d,hd,he⟩ := hf
  obtain ⟨h3,h4,c,hc,hc'⟩ := hu
  refine ⟨h1.mul h3,h2.mul h4,fun n => d n * u n + g n * c n,?_,fun n => ?_⟩
  · simpa using (hd.mul h3).add (h2.mul hc)
  linear_combination u n * he n + g n * hc' n

lemma Agree.prod {β : Type*} (s : Finset β) {F G : β → ℕ → ℂ} {z : β → ℂ}
    (h : ∀ i, Agree t (F i) (G i) (z i)) :
    Agree t (fun n => ∏ i ∈ s, F i n) (fun n => ∏ i ∈ s, G i n) (∏ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact fixed _ _
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

lemma Agree.sum {β : Type*} (s : Finset β) {F G : β → ℕ → ℂ} {z : β → ℂ}
    (h : ∀ i, Agree t (F i) (G i) (z i)) :
    Agree t (fun n => ∑ i ∈ s, F i n) (fun n => ∑ i ∈ s, G i n) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact fixed _ _
  | insert i s hi ih =>
    simp only [sum_insert hi]
    obtain ⟨h1,h2,d,hd,he⟩ := h i
    obtain ⟨h3,h4,c,hc,hc'⟩ := ih
    refine ⟨h1.add h3,h2.add h4,fun n => d n+c n,?_,fun n => ?_⟩
    · simpa using hd.add hc
    linear_combination he n + hc' n

lemma Agree.det (F G : ℕ → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ)
    (h : ∀ i j, Agree t (fun n => F n i j) (fun n => G n i j) (Z i j)) :
    Agree t (fun n => (F n).det) (fun n => (G n).det) Z.det := by
  simp only [Matrix.det_apply']
  refine Agree.sum _ (fun σ => ?_)
  exact (Agree.fixed t (↑↑(Equiv.Perm.sign σ))).mul (Agree.prod _ fun i => h (σ i) i)

lemma Agree.vary (ht : Tendsto t atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 x)) (z : ℂ) :
    Agree t (fun n => z+t n*f n) (fun n => z+t n*x) z := by
  refine ⟨?_,?_,fun n => f n-x,?_,fun n => ?_⟩
  · simpa using (ht.mul hf).const_add z
  · simpa using (ht.mul_const x).const_add z
  · simpa using hf.sub_const x
  ring

end SimilarityDimension
