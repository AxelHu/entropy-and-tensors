import AffineEmbeddings.Conjugate
import AffineEmbeddings.Direction

/-! Keep the operator norm on the source direction away from zero. No lower Lipschitz bound. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {X : Set E} {p : Sim E} {q : Sim F} {f : Emb E F} {a : ℝ}

def sizeOn (X : Set E) (f : Emb E F) : ℝ := ‖ContinuousLinearMap.compL ℝ (dir X) E F f.1 (dir X).subtypeL‖

lemma sizeOn_nn (X : Set E) (f : Emb E F) : 0 ≤ sizeOn X f := norm_nonneg _

@[fun_prop] lemma continuous_sizeOn (X : Set E) : Continuous (sizeOn (F:=F) X) := by
  change Continuous (fun f : Emb E F =>
    ‖ContinuousLinearMap.compL ℝ (dir X) E F f.1 (dir X).subtypeL‖)
  fun_prop

lemma sizeOn_bound {x : E} (h : x ∈ dir X) : ‖f.1 x‖ ≤ sizeOn X f * ‖x‖ :=
  (f.1.comp (dir X).subtypeL).le_opNorm ⟨x,h⟩

lemma sizeOn_le (ha : 0 ≤ a) (h : ∀ x ∈ dir X, ‖f.1 x‖ ≤ a*‖x‖) : sizeOn X f ≤ a :=
  (f.1.comp (dir X).subtypeL).opNorm_le_bound ha (fun x => h _ x.property)

lemma sizeOn_pos {x y : E} (hx : x ∈ X) (hy : y ∈ X) (h : ev f x ≠ ev f y) :
    0 < sizeOn X f := by
  have hd := dist_pos.mpr h
  rw [dist_eq_norm,ev_sub] at hd
  exact pos_of_mul_pos_left (hd.trans_le (sizeOn_bound (sub_mem_dir hx hy))) (norm_nonneg _)

lemma sizeOn_push [FiniteDimensional ℝ E] (hp : Set.MapsTo p.act X X) (q : Sim F) (f : Emb E F) :
    q.r⁻¹*p.r*sizeOn X f ≤ sizeOn X (push p q f) := by
  have hpos := mul_pos (inv_pos.mpr q.pos) p.pos
  rw [← le_div_iff₀' hpos]
  apply sizeOn_le (div_nonneg (sizeOn_nn _ _) hpos.le)
  intro x hx
  have hv := sizeOn_bound (f:=push p q f) (Sim.unrotate_dir hp hx)
  rw [norm_push_linear,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] at hv
  rwa [div_mul_eq_mul_div,le_div_iff₀' hpos]

end AffineEmbeddings
