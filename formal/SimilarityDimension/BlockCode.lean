import SimilarityDimension.Record

/-! Block multiplicity cost is logarithmic in the number of independent copies. -/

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

variable (V : Submodule ℝ E) {k : ℕ} {c d : ℝ} {b f : ℕ}

theorem records (h : D.Stable V) (t a m : ℕ) :
    Nonempty (D.Record V (t*a) m (t*D.colorH V a) (((m+1)^Fintype.card (W A a))^t)) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul,Nat.cast_zero,zero_mul,pow_zero]
    exact ⟨D.emptyBook V m⟩
  | succ t ih =>
    obtain ⟨L⟩ := ih
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ⟨L.paste (D.singleBook V a m) h⟩

def still (x : W A n) := coord (D.sideP V x)

lemma still_sum (x : Fin m → W A n) :
    familySum (Fin m) (D.still V) x = coord (∑ i, D.sideP V (x i)) := by
  funext i
  simp [familySum,still,coord,inner_sum]

variable {D V}

lemma Record.mass (L : D.Record V n m c b) (v : W A n) (hb : 0 < b) :
    (words (post (D.law n) L.label v) m).H (familySum (Fin m) (D.still V)) ≤
      Real.log b := by
  have hv := words_pos D.μ D.pos v
  refine H_support _ _ ((L.book v).image coord) ?_ (by positivity)
    (Nat.cast_le.mpr (card_image_le.trans (L.cap _)))
  intro x hx
  rw [D.still_sum]
  refine mem_image.mpr ⟨_,L.inside v x (fun i => ?_),rfl⟩
  exact ((post_pos _ _ hv).mp ((maps_at (Fin m) _ i).positive hx)).2

lemma Record.sum_price {t a : ℕ}
    (L : D.Record V n m c (((m+1)^Fintype.card (W A a))^t)) (v : W A n) :
    (words (post (D.law n) L.label v) m).H (familySum (Fin m) (D.still V)) ≤
      t * (Fintype.card (W A a) * Real.log ((m:ℝ)+1)) := by
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow]
    using L.mass v (by positivity)

end SIFS

end SimilarityDimension
