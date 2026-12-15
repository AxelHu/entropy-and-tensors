import AffineEmbeddings.Conjugate

/-! Parallel affine maps measured by the variation of their difference. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def delta (f g : Emb E F) (x : E) := ev f x - ev g x

def Osc (X : Set E) (f g : Emb E F) (r : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, dist (delta f g x) (delta f g y) ≤ r

variable {f g f' g' : Emb E F} {r s : ℝ} {x y : E} {X : Set E}

lemma delta_sub (f g : Emb E F) (x y : E) :
    delta f g x - delta f g y = (f.1-g.1) (x-y) := by
  rw [delta,delta,sub_sub_sub_comm,ev_sub,ev_sub]
  rfl

lemma Osc.shift (h : Osc X f g r) (hx : x ∈ X) (hy : y ∈ X) :
    dist (ev f x) (ev g x) ≤ dist (ev f y) (ev g y) + r := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (norm_le_norm_add_norm_sub _ _).trans
  exact add_le_add le_rfl (by simpa only [dist_eq_norm,delta] using h _ hy _ hx)

lemma Osc.mono (h : Osc X f g r) (hrs : r ≤ s) : Osc X f g s :=
  fun x hx y hy => (h x hx y hy).trans hrs

lemma Osc.symm (h : Osc X f g r) : Osc X g f r := by
  intro x hx y hy
  have hd : ∀ z, delta g f z = -delta f g z := fun z => (neg_sub _ _).symm
  rw [hd,hd,dist_neg_neg]
  exact h _ hx _ hy

lemma delta_push (p : Sim E) (q : Sim F) (f g : Emb E F) (x : E) :
    delta (push p q f) (push p q g) x = q.r⁻¹ • q.U.symm (delta f g (p.act x)) := by
  rw [delta,ev_push,ev_push,Sim.back_sub]
  rfl

lemma Osc.push (h : Osc X f g r) {p : Sim E} (hp : Set.MapsTo p.act X X) (q : Sim F) :
    Osc X (AffineEmbeddings.push p q f) (AffineEmbeddings.push p q g) (r/q.r) := by
  intro x hx y hy
  rw [delta_push,delta_push,dist_eq_norm,← smul_sub,← map_sub,
    norm_smul_of_nonneg (inv_pos.mpr q.pos).le,LinearIsometryEquiv.norm_map,
    ← dist_eq_norm,inv_mul_le_iff₀ q.pos,mul_div_cancel₀ _ q.ne]
  exact h _ (hp hx) _ (hp hy)

lemma Osc.add (h : Osc X f g r) (h' : Osc X g g' s) : Osc X f g' (r+s) := by
  have he : ∀ z, delta f g' z = delta f g z + delta g g' z := by
    intro z; rw [delta,delta,delta]; abel
  intro x hx y hy
  rw [he,he]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (h _ hx _ hy) (h' _ hx _ hy))

lemma osc_of_close {w : F} (h : ∀ x ∈ X, dist (delta f g x) w ≤ r) :
    Osc X f g (2*r) := by
  intro x hx y hy
  rw [two_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add (h _ hx) (h _ hy))

end AffineEmbeddings
