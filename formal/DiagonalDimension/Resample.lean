import DiagonalDimension.Sampling
import DiagonalDimension.Bundle

/-! Stationary replacement kernels on a common finite alphabet. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] {t : ℕ}

namespace DIFS
variable (D : DIFS A I) (S : Finset I) (ε : ℝ) (B : Bundle t J)

def propAt (a n : ℕ) (x : W A t) := D.sampled S ε (D.past x a) (D.block a n x)

def pad (t a : ℕ) {n : ℕ} (y : W A n) := update a n (fun _ : Fin t => D.fallback) y

def draw (x : W A t) (j : J) : Law (W A t) :=
  push (D.propAt S ε (B.a j) (B.n j) x) (D.pad t (B.a j))

omit [Fintype J] in
lemma draw_maps (x : W A t) (j : J) :
    maps (D.draw S ε B x j) (D.propAt S ε (B.a j) (B.n j) x) (D.block (B.a j) (B.n j)) := by
  intro f
  unfold draw
  rw [← maps_push _ _ (fun z => f (D.block (B.a j) (B.n j) z))]
  simp only [pad,D.read_update (B.fit j)]

lemma change_mean {a n : ℕ} (h : n+a ≤ t) (f : W A t → ℝ) :
    mean (D.law t) (fun x => mean (D.propAt S ε a n x) (fun y => f (update a n x y))) =
    mean (D.law t) f := by
  obtain ⟨l,rfl⟩ : ∃ l, t = l+(n+a) := ⟨t-(n+a),by omega⟩
  let g (x : W A (l+(n+a))) := mean (D.propAt S ε a n x) (fun y => f (update a n x y))
  refine Eq.trans (maps_merge D.μ l n a g).symm (Eq.trans ?_ (maps_merge D.μ l n a f))
  rw [mean_indep (words D.μ l) (indep (words D.μ n) (words D.μ a)) (fun u z => g (merge u z.1 z.2)),
      mean_indep (words D.μ l) (indep (words D.μ n) (words D.μ a)) (fun u z => f (merge u z.1 z.2))]
  refine mean_eq _ fun u _ => ?_
  rw [mean_indep (words D.μ n) (words D.μ a) (fun w z => g (merge u w z)),
      mean_indep (words D.μ n) (words D.μ a) (fun w z => f (merge u w z)),mean_mul,mean_mul _ _ (fun w z => f (merge u w z))]
  refine mean_eq _ fun z _ => ?_
  simp only [g,propAt,past,block,readBlock_mid,readBlock_end,D.merge_update]
  exact D.mean_sampled S ε (D.L z) n (fun w => f (merge u w z))

omit [Fintype J] in
lemma draw_mean (i : J) (f : W A t → ℝ) :
    mean (D.law t) (fun x => mean (D.draw S ε B x i)
      (fun z => f (update (B.a i) (B.n i) x (D.block (B.a i) (B.n i) z)))) =
      mean (D.law t) f := by
  refine Eq.trans ?_ (D.change_mean S ε (B.fit i) f)
  exact mean_eq _ fun x _ => D.draw_maps S ε B x i (fun y => f (update (B.a i) (B.n i) x y))

end DIFS

end DiagonalDimension
