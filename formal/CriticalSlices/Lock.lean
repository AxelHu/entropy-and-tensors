import FixedSlices.Kernel

/-! A kernel rigid for all near-extremizers, and a gap outside it. -/

noncomputable section
namespace FixedSlices.Prices
open Module
open scoped Classical
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Prices I E)

theorem universal_kernel :
    ∃ V, P.ok V ∧ 1 ≤ finrank ℝ V ∧
      (∀ t : ℝ, 0 < t → ∃ η : ℝ, 0 < η ∧ ∀ i,
        P.D - η < P.q i ⊥ → P.q i V ≤ P.q i ⊥ + t) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → ∃ i,
        P.D - t < P.q i ⊥ ∧ ∀ W, P.ok W → ¬ W ≤ V → P.q i ⊥ + δ < P.q i W := by
  obtain ⟨k,hk,hu,c,hc,hs⟩ := P.rank_choice
  obtain ⟨r,hr,hp⟩ := P.pair hu c hc
  obtain ⟨i,hi,si⟩ := hs r hr
  obtain ⟨V,hv,kv,ev,_⟩ := hp i i hi hi
  have ref (s : ℝ) (h : 0 < s) : ∃ j, P.D - s < P.q j ⊥ ∧
      P.Scarce k c j ∧ P.q j V ≤ P.q j ⊥ + c/2 := by
    obtain ⟨j,hj,sj⟩ := hs (min r s) (by positivity)
    rw [sub_lt_comm,lt_min_iff] at hj
    obtain ⟨W,hw,kw,ei,ej⟩ := hp i j hi (sub_lt_comm.mp hj.1)
    have eq := P.unique si hv hw kv kw ev ei
    subst W
    exact ⟨j,sub_lt_comm.mp hj.2,sj,ej⟩
  refine ⟨V,hv,hk.trans kv,?_,c/2,by positivity,?_⟩
  · intro t ht
    obtain ⟨η,hη,hq⟩ := P.pair hu (min t c) (by positivity)
    obtain ⟨j,hj,sj,ej⟩ := ref η hη
    refine ⟨η,hη,fun l hl => ?_⟩
    obtain ⟨U,ho,ku,eu,el⟩ := hq j l hj hl
    have eq := P.unique sj hv ho kv ku ej (eu.trans (by gcongr; exact min_le_right _ _))
    subst U
    linarith [min_le_left t c]
  · intro t ht
    obtain ⟨j,hj,sj,ej⟩ := ref t ht
    refine ⟨j,hj,fun W hw h => ?_⟩
    by_contra! small
    obtain ⟨ho,he⟩ := P.join j V W hv hw
    have hm := sj _ ho (by linarith)
    have eq : V = V ⊔ W := Submodule.eq_of_le_of_finrank_le le_sup_left (hm.trans kv)
    exact h (le_sup_right.trans_eq eq.symm)

end FixedSlices.Prices
