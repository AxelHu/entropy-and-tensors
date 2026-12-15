import AffineEmbeddings.Similarities

/-! The action of a pair of similarities on affine parameters. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Emb (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := (E →L[ℝ] F) × F

def ev (f : Emb E F) (x : E) : F := f.2 + f.1 x

@[simp] lemma ev_zero (f : Emb E F) : ev f 0 = f.2 := by simp [ev]

lemma ev_sub (f : Emb E F) (x y : E) : ev f x - ev f y = f.1 (x-y) := by
  rw [map_sub, ev, ev]
  abel

@[fun_prop] lemma continuous_ev (x : E) : Continuous (fun f : Emb E F => ev f x) := by
  unfold ev
  fun_prop

lemma emb_ext {f g : Emb E F} (h : ∀ x, ev f x = ev g x) : f = g := by
  have hz := h 0
  rw [ev_zero, ev_zero] at hz
  refine Prod.ext ?_ hz
  ext x
  exact add_left_cancel (a:=g.2) (by simpa only [ev,hz] using h x)

def lin (p : Sim E) : E →L[ℝ] E := p.U.toContinuousLinearEquiv.toContinuousLinearMap

def invLin (p : Sim E) : E →L[ℝ] E :=
  p.U.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma lin_apply (p : Sim E) (x : E) : lin p x = p.U x := rfl

@[simp] lemma invLin_apply (p : Sim E) (x : E) : invLin p x = p.U.symm x := rfl

variable (p : Sim E) (q : Sim F)

def push (f : Emb E F) : Emb E F :=
  ((q.r⁻¹ * p.r) • (invLin q).comp (f.1.comp (lin p)), q.back (ev f p.b))

lemma push_linear (f : Emb E F) (x : E) :
    (push p q f).1 x = (q.r⁻¹ * p.r) • q.U.symm (f.1 (p.U x)) := rfl

lemma norm_push_linear (f : Emb E F) (x : E) :
    ‖(push p q f).1 x‖ = (q.r⁻¹ * p.r) * ‖f.1 (p.U x)‖ := by
  rw [push_linear, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (mul_pos (inv_pos.mpr q.pos) p.pos).le]

lemma ev_push (f : Emb E F) (x : E) :
    ev (push p q f) x = q.back (ev f (p.act x)) := by
  rw [ev, push_linear]
  change q.back (ev f p.b) + _ = _
  simp only [Sim.back, Sim.act, ev, map_add, map_smul, map_sub, mul_smul, smul_sub, smul_add]
  abel

lemma push_inj : Function.Injective (push p q) := by
  intro f g h
  apply emb_ext
  intro x
  have he := congrArg (fun z => q.act (ev z (p.back x))) h
  simpa only [ev_push, Sim.act_back] using he

lemma ev_smul_vsub (c : ℝ) (f g h : Emb E F) (x : E) :
    ev (c • (f-g)+h) x = c • (ev f x - ev g x) + ev h x := by
  change (c • (f.2 - g.2) + h.2) + (c • (f.1 x - g.1 x) + h.1 x) =
    c • ((f.2 + f.1 x) - (g.2 + g.1 x)) + (h.2 + h.1 x)
  rw [smul_sub, smul_sub, smul_sub, smul_add, smul_add]
  abel

lemma push_smul_vsub (c : ℝ) (f g h : Emb E F) :
    push p q (c • (f-g)+h) = c • (push p q f - push p q g) + push p q h := by
  apply emb_ext
  intro x
  simp only [ev_push, ev_smul_vsub]
  simp only [Sim.back, map_add, map_smul, map_sub,
    smul_add, smul_sub, smul_comm (q.r⁻¹) c]
  abel

def affinePush : Emb E F →ᵃ[ℝ] Emb E F :=
  AffineMap.mk' (push p q)
    { toFun := fun f => push p q f - push p q 0
      map_add' := by
        intro f g
        have h := push_smul_vsub p q 1 f 0 g
        rw [sub_zero, one_smul, one_smul] at h
        rw [h]
        abel
      map_smul' := by
        intro c f
        have h := push_smul_vsub p q c f 0 0
        rw [sub_zero, add_zero] at h
        simp only [h, RingHom.id_apply, add_sub_cancel_right] }
    0 (by intro f; change _ = (push p q (f-0) - push p q 0) + push p q 0; simp)

@[simp] lemma affinePush_apply (f : Emb E F) : affinePush p q f = push p q f := rfl

@[fun_prop] lemma continuous_push : Continuous (push p q) := by
  change Continuous (fun f : Emb E F =>
    ((q.r⁻¹ * p.r) • ContinuousLinearMap.compL ℝ E F F (invLin q)
       (ContinuousLinearMap.compL ℝ E E F f.1 (lin p)), q.back (ev f p.b)))
  fun_prop

lemma push_cat {A B : Type*} (φ : A → Sim E) (ψ : B → Sim F)
    (u v : List A) (w z : List B) (f : Emb E F) :
    push (word φ (u++v)) (word ψ (w++z)) f =
      push (word φ v) (word ψ z) (push (word φ u) (word ψ w) f) := by
  apply emb_ext
  intro x
  simp only [ev_push, word_act_cat, word_back_cat]

end AffineEmbeddings
