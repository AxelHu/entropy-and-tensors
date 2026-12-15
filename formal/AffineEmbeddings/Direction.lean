import AffineEmbeddings.Similarities

/-! Affine spans need not fill the ambient source space. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def dir (X : Set E) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ x ∈ X, ∃ y ∈ X, x-y = v}

variable {X : Set E}

lemma sub_mem_dir {x y : E} (hx : x ∈ X) (hy : y ∈ X) : x - y ∈ dir X :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

lemma dir_mono {X' : Set E} (h : X ⊆ X') : dir X ≤ dir X' := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact sub_mem_dir (h hx) (h hy)

lemma Sim.rotate_dir {p : Sim E} (h : Set.MapsTo p.act X X) {v : E}
    (hv : v ∈ dir X) : p.U v ∈ dir X := by
  induction hv using Submodule.span_induction with
  | mem v hm =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hm
    have hd := sub_mem_dir (h hx) (h hy)
    rw [p.act_sub] at hd
    simpa only [inv_smul_smul₀ p.ne] using (dir X).smul_mem p.r⁻¹ hd
  | zero => rw [map_zero]; exact (dir X).zero_mem
  | add x y _ _ h₁ h₂ => rw [map_add]; exact (dir X).add_mem h₁ h₂
  | smul c x _ h₁ => rw [map_smul]; exact (dir X).smul_mem c h₁

lemma Sim.unrotate_dir [FiniteDimensional ℝ E] {p : Sim E}
    (h : Set.MapsTo p.act X X) {v : E} (hv : v ∈ dir X) :
    p.U.symm v ∈ dir X := by
  let T := p.U.toLinearEquiv
  have he : (dir X).map (T : E →ₗ[ℝ] E) = dir X := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (T.finrank_map_eq _)
    rintro _ ⟨x,hx,rfl⟩
    exact Sim.rotate_dir h hx
  obtain ⟨x,hx,hv'⟩ := Submodule.mem_map.mp (he.symm ▸ hv :
      v ∈ (dir X).map (T : E →ₗ[ℝ] E))
  change p.U x = v at hv'
  rwa [← hv', LinearIsometryEquiv.symm_apply_apply]

lemma Sim.fixed {p : Sim E} (hp : p.r < 1) (hc : IsCompact X)
    (hn : X.Nonempty) (h : Set.MapsTo p.act X X) : ∃ x ∈ X, p.act x = x := by
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn
    ((p.continuous_act.dist continuous_id).continuousOn)
  refine ⟨x,hx,?_⟩
  by_contra hne
  have hm : dist (p.act x) x ≤ dist (p.act (p.act x)) (p.act x) := hmin (h hx)
  rw [Sim.dist_act] at hm
  exact (mul_lt_of_lt_one_left (dist_pos.mpr hne) hp).not_ge hm

lemma Sim.unique {p : Sim E} (hp : p.r < 1) {x y : E}
    (hx : p.act x = x) (hy : p.act y = y) : x = y := by
  by_contra h
  have hr := p.dist_act x y
  rw [hx,hy] at hr
  exact (mul_lt_of_lt_one_left (dist_pos.mpr h) hp).ne hr.symm

end AffineEmbeddings
