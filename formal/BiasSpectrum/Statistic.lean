import BiasSpectrum.Fixed

/-! A scalar statistic that is strictly increasing on comparable laws
reflects every derivative, not merely the last one. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]


section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] {C : Set X} {F : X → Y}

theorem stage_local_separation (hc : IsCompact C) (hf : Continuous F)
    (hs : ∀ x ∈ C, ∀ᶠ z in 𝓝 x, z ∈ C → F z = F x → z = x) (a : Rank) :
    stage (F '' C) a = F '' stage C a := by
  apply Subset.antisymm (compact_stage_image hc hf a)
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rintro _ ⟨x,hx,rfl⟩
    have hx' := stage_subset _ _ hx
    refine mem_stage.mpr ⟨mem_image_of_mem _ hx',?_⟩
    intro b hb
    apply accPt_iff_nhds.mpr
    intro V hv
    have hh := inter_mem (hf.continuousAt.preimage_mem_nhds hv) (hs x hx')
    obtain ⟨z,⟨⟨hz,hz'⟩,hZ⟩,hn⟩ := accPt_iff_nhds.mp ((mem_stage.mp hx).2 b hb) _ hh
    exact ⟨F z,⟨hz,ih b hb (mem_image_of_mem _ hZ)⟩,fun e => hn (hz' (stage_subset _ _ hZ) e)⟩
end

variable [Fintype A] [Nonempty κ] {d : ℕ} {F : Law A → ℝ}

lemma laws_real (h : FieldInverse κ) (hk : 2 ≤ Fintype.card κ)
    {μ : Law A} (hμ : μ ∈ laws κ A) (χ : AddChar A ℂ) :
    μ χ = (‖μ χ‖ : ℂ) := by
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨⟨M,rfl⟩,_⟩ := laws_represent h hk
    (fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero)) μ hμ
  obtain ⟨i⟩ := (inferInstance : Nonempty κ)
  exact mean_eq_bias (incident_switch i) (M.linear i) χ

def StrictStatistic (F : Law A → ℝ) : Prop :=
  Continuous F ∧ (∀ μ ν, below μ ν → F μ ≤ F ν) ∧
    ∀ μ ν, below μ ν → F μ = F ν → below ν μ

lemma statistic_closed (hk : 2 ≤ Fintype.card κ) (hf : Continuous F) :
    closure (F '' genuine κ A) = F '' laws κ A := by
  apply Subset.antisymm (closure_minimal (image_mono subset_closure)
    ((laws_compact hk).image hf).isClosed)
  exact image_closure_subset_closure_image hf

theorem statistic_stage (h : FieldInverse κ) (hk : 2 ≤ Fintype.card κ)
    (hs : StrictStatistic F) (a : Rank) :
    stage (closure (F '' genuine κ A)) a = F '' stage (laws κ A) a := by
  rw [statistic_closed hk hs.1]
  refine stage_local_separation (laws_compact hk) hs.1 ?_ a
  intro μ hμ
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have hm := (laws_represent h hk
    (fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero)) μ hμ).2
  filter_upwards [hm] with ν hv
  intro hν e
  have he := hs.2.2 μ ν (hv hν) e.symm
  funext χ
  exact (laws_real h hk hν χ).trans
    ((congrArg Complex.ofReal (le_antisymm (he χ) (hv hν χ))).trans (laws_real h hk hμ χ).symm)

theorem statistic_last (h : FieldInverse κ) (hk : Fintype.card κ = d+2)
    (hs : StrictStatistic F) :
    stage (closure (F '' genuine κ A)) (ω^(d:Rank)*(primeLength (Nat.card A) : Rank)) =
      {F independent} := by
  rw [statistic_stage h (by omega) hs,laws_last h hk,image_singleton]

theorem statistic_order (h : FieldInverse κ) (hk : 2 ≤ Fintype.card κ) (hs : StrictStatistic F) :
    (closure (F '' genuine κ A)).WellFoundedOn (· > ·) := by
  rw [statistic_closed hk hs.1]
  have hc := (laws_compact (A:=A) hk).image hs.1
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  apply no_increasing_chain hc.bddAbove hc.isClosed
  exact fun x _ => minimum_image (laws_compact hk) hs.1
    (fun μ hμ => (laws_represent h hk
      (fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero)) μ hμ).2)
    hs.2.1 x

#print axioms statistic_stage
#print axioms statistic_last
#print axioms statistic_order

end
end BiasSpectrum
