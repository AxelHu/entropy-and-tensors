import AffineEmbeddings.Conjugate
import AffineEmbeddings.Spin

/-! Split a recurrent affine family into anchor and linear components, even for singular maps. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {S : Set (Emb E F)} {p : Sim E} {q : Sim F} {z z' : E} {f g : Emb E F}

lemma undo_fixed (hf : push p q f = g) (hz : p.act z = z) :
    ev f z = q.act (ev g z) := by
  rw [← hf,ev_push,hz,Sim.act_back]

lemma undo_linear (hf : push p q f = g) (u : E) :
    ‖f.1 u‖ = (q.r/p.r) * ‖g.1 (p.U.symm u)‖ := by
  rw [← hf,norm_push_linear,LinearIsometryEquiv.apply_symm_apply]
  field_simp [p.ne,q.ne]

lemma undo_gap {f' g' : Emb E F} (hf : push p q f' = f)
    (hg : push p q g' = g) (u : E) :
    ‖(f'.1-g'.1) u‖ = (q.r/p.r) * ‖(f.1-g.1) (p.U.symm u)‖ := by
  rw [← hf,← hg,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    push_linear,push_linear,LinearIsometryEquiv.apply_symm_apply,← smul_sub,← map_sub,
    norm_smul_of_nonneg (mul_pos (inv_pos.mpr q.pos) p.pos).le,LinearIsometryEquiv.norm_map]
  field_simp [p.ne,q.ne]

lemma undo_pair (hz : p.act z = z)
    (rev : ∀ t ∈ S, ∃ s ∈ S, push p q s = t)
    (hf : f ∈ S) (hg : g ∈ S) (n : ℕ) :
    ∃ f' ∈ S, ∃ g' ∈ S,
      (∀ v : E, ‖(f'.1-g'.1) v‖ = (q.r/p.r)^n * ‖(f.1-g.1) (p.U.symm^[n] v)‖) ∧
      dist (ev f' z) (ev g' z) = q.r^n * dist (ev f z) (ev g z) := by
  induction n with
  | zero => exact ⟨f,hf,g,hg,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,v,hv,ha,he⟩ := ih
    obtain ⟨u',hu',e₁⟩ := rev u hu
    obtain ⟨v',hv',e₂⟩ := rev v hv
    refine ⟨u',hu',v',hv',?_,?_⟩
    · intro w
      rw [undo_gap e₁ e₂,ha,Function.iterate_succ_apply,pow_succ',mul_assoc]
    rw [undo_fixed e₁ hz,undo_fixed e₂ hz,Sim.dist_act,he,pow_succ',mul_assoc]

variable [FiniteDimensional ℝ E]

lemma undo_equal (hr : p.r < 1) (hz : p.act z = z)
    (rev : ∀ t ∈ S, ∃ s ∈ S, push p q s = t)
    (pair : ∀ u ∈ S, ∀ v ∈ S, dist (ev u z') (ev v z') = dist (ev u z) (ev v z))
    (hf : f ∈ S) (hg : g ∈ S) : f.1 (z-z') = g.1 (z-z') := by
  have hm : ‖(f.1-g.1) (z-z')‖ ≤ 0 := by
    apply spin_zero p.U.symm (z-z') (fun u => ‖(f.1-g.1) u‖)
      (by fun_prop) p.pos.le hr (C := 2 * dist (ev f z) (ev g z))
    intro n
    obtain ⟨a,ha,b,hb,hd,he⟩ := undo_pair hz rev hf hg n
    have hle : ‖(a.1-b.1) (z-z')‖ ≤ 2 * (q.r^n * dist (ev f z) (ev g z)) := by
      rw [ContinuousLinearMap.sub_apply,← ev_sub,← ev_sub,sub_sub_sub_comm,← he,two_mul]
      apply (norm_sub_le _ _).trans
      rw [← dist_eq_norm,← dist_eq_norm,pair _ ha _ hb]
    rw [hd,div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos p.pos n)] at hle
    apply le_of_mul_le_mul_left _ (pow_pos q.pos n)
    exact hle.trans_eq (by ring)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hm (norm_nonneg _)))

lemma undo_resonance (hr : p.r < 1)
    (hz : p.act z = z) (rev : ∀ t ∈ S, ∃ s ∈ S, push p q s = t)
    (fw : ∀ t ∈ S, push p q t ∈ S)
    (pair : ∀ u ∈ S, ∀ v ∈ S, dist (ev u z') (ev v z') = dist (ev u z) (ev v z))
    (hf : f ∈ S) (hne : ev f z ≠ ev f z') : p.r = q.r := by
  have hp : 0 < ‖f.1 (z-z')‖ := by rw [← ev_sub,← dist_eq_norm]; exact dist_pos.mpr hne
  have he (n : ℕ) (g : Emb E F) (hg : g ∈ S) :
      ‖g.1 (p.U^[n] (z-z'))‖ = (q.r/p.r)^n * ‖f.1 (z-z')‖ := by
    induction n generalizing g with
    | zero => simp [undo_equal hr hz rev pair hg hf]
    | succ n ih =>
      rw [Function.iterate_succ_apply',undo_linear (q:=q) (p:=p) (f:=g) rfl,
        LinearIsometryEquiv.symm_apply_apply,ih _ (fw _ hg),pow_succ',mul_assoc]
  rcases lt_trichotomy p.r q.r with h | h | h
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖f.1‖*‖z-z'‖/‖f.1 (z-z')‖)
      ((one_lt_div p.pos).mpr h)
    have hnorm : ‖p.U^[n] (z-z')‖ = ‖z-z'‖ := by
      clear hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply',LinearIsometryEquiv.norm_map,ih]
    have ht := f.1.le_opNorm (p.U^[n] (z-z'))
    rw [he _ f hf,hnorm] at ht
    exact ((div_lt_iff₀ hp).mp hn).not_ge ht |>.elim
  · exact h
  have hle := spin_zero p.U (z-z') (fun u => ‖f.1 u‖) (by fun_prop)
    (div_pos q.pos p.pos).le ((div_lt_one p.pos).mpr h) (C := ‖f.1 (z-z')‖)
    (fun n => (he n f hf).le)
  exact (hp.not_ge hle).elim

end AffineEmbeddings
