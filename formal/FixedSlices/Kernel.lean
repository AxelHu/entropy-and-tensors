import FixedSlices.Selection

/-! One fixed nonzero kernel works at *arbitrarily* small deficits. -/
noncomputable section
namespace FixedSlices.Prices
open Module
open scoped Classical
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Prices I E)

theorem fixed_kernel :
    ∃ V, P.ok V ∧ 1 ≤ finrank ℝ V ∧ ∀ t : ℝ, 0 < t → ∃ i,
      P.D - t < P.q i ⊥ ∧ P.q i V ≤ P.q i ⊥ + t ∧
      ∀ W, P.ok W → V < W → P.q i V < P.q i W := by
  obtain ⟨k,hk,hu,c,hc,hs⟩ := P.rank_choice
  obtain ⟨r,hr,hp⟩ := P.pair hu c hc
  obtain ⟨i,hi,si⟩ := hs r hr
  obtain ⟨V,hv,kv,ev,_⟩ := hp i i hi hi
  refine ⟨V,hv,hk.trans kv,fun t ht => ?_⟩
  obtain ⟨η,hη,hq⟩ := hu (min t (c/2)) (by positivity)
  obtain ⟨j,hj,sj⟩ := hs (min η (min r t)) (by positivity)
  rw [sub_lt_comm,lt_min_iff,lt_min_iff] at hj
  obtain ⟨W,hw,kw,ei,ej⟩ := hp i j hi (sub_lt_comm.mp hj.2.1)
  have eq := P.unique si hv hw kv kw ev ei
  subst W
  obtain ⟨U,ho,ku,eu⟩ := hq j (sub_lt_comm.mp hj.1)
  have eq := P.unique sj hv ho kv ku ej (eu.trans (by gcongr; exact min_le_right _ _))
  subst U
  refine ⟨j,sub_lt_comm.mp hj.2.2,eu.trans (by gcongr; exact min_le_left _ _),?_⟩
  intro W hw hl
  by_contra! h
  have hg := sj W hw (by linarith)
  exact (Submodule.finrank_lt_finrank_of_lt hl).not_ge (hg.trans kv)

end FixedSlices.Prices
