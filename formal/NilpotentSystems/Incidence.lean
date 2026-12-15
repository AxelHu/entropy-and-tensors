import NilpotentSystems.Carry

/-! On a lattice, subgroup incidence of a class-c word map cuts out congruences of degree at most c. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {I G : Type} [Group G] [Finite G] {c : ℕ}

theorem descent {n : ℕ} (hc : lowerCentralSeries G (n+c) = ⊥) (K H : Subgroup G)
    (hH : H ≤ layer G (n+1)) : Solves n c K H := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    intro I J t w S z f hw hs hz hf hg
    by_cases hn : H = ⊥
    · have h₀ (x) : f x = 1 := mem_bot.mp (hn ▸ hg x)
      simpa [h₀] using hs
    obtain ⟨u,hu,huc,hh,hn⟩ := layer_start hc hn
    have hnu : n < u := by
      by_contra! h
      exact hn (hH.trans (layer_anti (by omega)))
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnu.le
    obtain ⟨p,hp,φ,hr,hℓ,a,ha,he⟩ := prime_step hu hh hn
    letI : Fact p.Prime := ⟨hp⟩
    have hdeg : degree w d (φ ∘ f) := fun s hs => hr.walk_zero hℓ hf hg s (by omega)
    obtain ⟨q,hq,hv⟩ := hdeg.lift hw
    have h : Solves n c K hr.rest := @ih _ (hr.strict ha he) ((hr.strict ha he).le.trans hH)
    rcases hr.absorb (K:=K) hp with ⟨b,hb,hk,he⟩ | hk
    · exact absorbed hw hs hz hf hg hr h hb hk he hh hq hv
    exact carried hw hs hz hf hg hr h ha he hk hp.pos (by omega) (by omega) hh hq hv

theorem weighted_incidence [Fintype I] {n : ℕ} (hc : lowerCentralSeries G (n+c) = ⊥)
    (K : Subgroup G) {f : Input I → G} (hf : Expr (fun _ => 1) n f)
    (hg : ∀ x, f x ∈ layer G (n+1)) : Cut c {x | f x ∈ K} := by
  have h := descent hc K (layer G (n+1)) le_rfl (I:=I) (z:=id)
    (fun _ => by decide : ∀ _ : I, 0 < 1) (Cut.all c) (fun i => Shadow.coord i) hf hg
  simpa using h

theorem incidence [Fintype I] (hc : lowerCentralSeries G c = ⊥) (K : Subgroup G)
    {f : Input I → G} (hf : Expr (fun _ => 1) 0 f) : Cut c {x | f x ∈ K} := by
  exact weighted_incidence (by simpa using hc) K hf (fun _ => mem_top _)

#print axioms descent
#print axioms incidence

end NilpotentSystems
