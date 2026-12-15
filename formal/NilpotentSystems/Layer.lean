import NilpotentSystems.Binomial

/-! The lower central filtration indexed with the whole group in weights zero and one. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {G : Type} [Group G] {a b : ℕ}

lemma rotate_le {L H K M : Subgroup G} [M.Normal]
    (hh : ⁅⁅H,K⁆,L⁆ ≤ M) (hk : ⁅⁅K,L⁆,H⁆ ≤ M) : ⁅⁅L,H⁆,K⁆ ≤ M := by
  have he (T : Subgroup G) : T ≤ M ↔ T.map (QuotientGroup.mk' M) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  rw [he,map_commutator,map_commutator] at hh hk ⊢
  exact commutator_commutator_eq_bot_of_rotate hh hk

lemma lower_bracket (G : Type) [Group G] (a b : ℕ) :
    ⁅lowerCentralSeries G a,lowerCentralSeries G b⁆ ≤ lowerCentralSeries G (a+b+1) := by
  induction a generalizing b with
  | zero =>
    rw [commutator_comm,zero_add]
    exact le_rfl
  | succ n ih =>
    change ⁅⁅lowerCentralSeries G n,⊤⁆,lowerCentralSeries G b⁆ ≤ _
    apply rotate_le
    · rw [commutator_comm (⊤ : Subgroup G),commutator_comm,
        show n+1+b+1 = n+(b+1)+1 by omega]
      exact ih (b+1)
    · rw [commutator_comm (lowerCentralSeries G b),show n+1+b+1 = n+b+1+1 by omega]
      exact commutator_mono (ih b) le_rfl

def layer (G : Type) [Group G] (d : ℕ) := lowerCentralSeries G (d-1)

instance layer_normal (G : Type) [Group G] (d : ℕ) : (layer G d).Normal := by
  unfold layer
  infer_instance

lemma layer_anti (h : a ≤ b) : layer G b ≤ layer G a :=
  lowerCentralSeries_antitone (Nat.sub_le_sub_right h 1)

lemma layer_bracket (G : Type) [Group G] (a b : ℕ) :
    ⁅layer G a,layer G b⁆ ≤ layer G (a+b) :=
  (lower_bracket G (a-1) (b-1)).trans (lowerCentralSeries_antitone (by omega))

end NilpotentSystems
