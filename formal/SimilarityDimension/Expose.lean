import SimilarityDimension.Watch

/-! Exact independent splitting around a backward passage, with a new guard as innermost variable. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {N M b ℓ : ℕ}

def arrange (x : W A ℓ) (v : W A n) (u : W A b) (w : W A k) :=
  cat (x,cat (v,cat (u,w)))

omit [Fintype A] in
lemma arrange_eq (x : W A ℓ) (v : W A n) (u : W A b) (w : W A k) :
    List.ofFn (arrange x v u w) = List.ofFn x ++ segment v u (List.ofFn w) := by
  simp [arrange,cat,segment,List.ofFn_fin_append]

omit [Fintype A] in
lemma arrange_suffix (x : W A ℓ) (v : W A n) (u : W A b) (w : W A k) :
    segment v u (List.ofFn w) <:+ List.ofFn (arrange x v u w) :=
  by rw [arrange_eq];exact List.suffix_append _ _

lemma tail_arrange (x : W A ℓ) (v : W A n) (u : W A b) (w : W A k) :
    D.tailAt k (arrange x v u w) = List.ofFn w := by
  have h := D.tail_given (arrange x v u w)
    ((segment_suffix v u (List.ofFn w)).trans (arrange_suffix x v u w))
  simpa only [List.length_ofFn] using h

lemma mean_cat (f : W A (ℓ+n) → ℝ) :
    mean (D.law (ℓ+n)) f =
    mean (D.law ℓ) (fun x => mean (D.law n) (fun y => f (cat (x,y)))) := by
  rw [←maps_cat D.μ ℓ n f]
  exact mean_indep _ _ (fun x y => f (cat (x,y)))

lemma expose_aux (f : W A n → W A b → W A k → ℝ) :
    mean (D.law n) (fun v => mean (D.law b) fun u => mean (D.law k) (f v u)) =
    mean (D.law k) (fun w => mean (D.law n) (fun v => mean (D.law b) fun u => f v u w)) := by
  simp_rw [fun v => mean_mul (D.law b) (D.law k) (f v)]
  exact mean_mul _ _ (fun v w => mean (D.law b) fun u => f v u w)

theorem expose (t : ℝ) (f : W A (ℓ+(n+(b+k))) → ℝ) :
    D.watch t k f =
    mean (D.law ℓ) (fun x => mean (D.law k) (fun w =>
      mark (D.Crossing t (List.ofFn w)) *
        mean (D.law n) (fun v => mean (D.law b) (fun u => f (arrange x v u w))))) := by
  rw [watch,mean_cat]
  apply mean_eq
  intro x _
  rw [mean_cat]
  simp_rw [D.mean_cat (ℓ:=b) (n:=k)]
  refine (D.expose_aux (fun v u w => mark (D.Crossing t (D.tailAt k (arrange x v u w))) *
    f (arrange x v u w))).trans ?_
  simp_rw [tail_arrange, mean_left]

end SIFS

end SimilarityDimension
