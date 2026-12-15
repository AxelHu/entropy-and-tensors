import DiagonalDimension.Replace
import DiagonalDimension.Push

/-! The maximizing cell sampler is stationary on a block, and constant on its own support. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {t m n a M : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I) (ε : ℝ)

variable (r : I → ℝ)

lemma sampled_pos {x y : W A n} (h : 0 < (D.sampled S ε r x).p y) :
    D.colors y = D.colors x ∧ D.chosen S ε r x y = D.chosen S ε r x x := by
  have he := (post_pos (D.fiber x) (D.chosen S ε r x) (D.fiber_pos.mpr rfl)).mp h
  exact ⟨D.fiber_pos.mp he.1,he.2⟩

lemma sampled_eq {x y : W A n} (h : 0 < (D.sampled S ε r x).p y) :
    D.sampled S ε r y = D.sampled S ε r x := by
  obtain ⟨he,hy⟩ := D.sampled_pos S ε r h
  have hf : D.fiber y = D.fiber x := post_eq _ _ he
  unfold sampled chosen
  rw [hf]
  exact post_eq _ _ hy

lemma score_sampled {x y : W A n} (h : 0 < (D.sampled S ε r x).p y) :
    D.score S ε r y = D.score S ε r x := by
  rw [score_eq,score_eq,D.sampled_eq S ε r h]

lemma mean_sampled (n : ℕ) (f : W A n → ℝ) :
    mean (D.law n) (fun x => mean (D.sampled S ε r x) f) = mean (D.law n) f := by
  let F x y := mean (post (D.fiber (n:=n) x) (D.chosen S ε r x) y) f
  have hh : ∀ x y, D.colors x = D.colors y → F x y = F y y := by
    intro x y he
    simp only [F,chosen,fiber,post_eq _ _ he]
  refine Eq.trans (disintegrate_on _ D.colors F hh).symm ?_
  refine Eq.trans ?_ (disintegrate _ D.colors f)
  exact mean_eq _ fun x _ => disintegrate (D.fiber x) (D.chosen S ε r x) f

omit [Fintype I] in
lemma read_update (h : n+a ≤ t) (x : W A t) (y : W A n) :
    D.block a n (update a n x y) = y := by
  obtain ⟨l,rfl⟩ : ∃ l, t = l+(n+a) := ⟨t-(n+a),by omega⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv l (n+a) (α:=A)).surjective x
  obtain ⟨⟨w,z⟩,rfl⟩ := (Fin.appendEquiv n a (α:=A)).surjective v
  change D.block a n (update a n (merge u w z) y) = y
  rw [D.merge_update,block,readBlock_mid]

omit [Fintype I] in
lemma block_away {b l : ℕ} (h : Disjoint (sites t a n) (sites t b l))
    (x : W A t) (y : W A n) :
    D.block b l (update a n x y) = D.block b l x := by
  apply readBlock_congr
  exact fun i hi => dif_neg (disjoint_left.mp h.symm hi)

end DIFS

end DiagonalDimension
