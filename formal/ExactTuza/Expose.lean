import ExactTuza.Split

/-! Exposing one missing exchange eliminates at least one possible b-subset, and forces a quantitative loss of conditional weight. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def exposed (s : Sys ι V a b) (i : ι) (x : V) (R : Finset V) : Prop :=
  insert x (s.Q i) ⊆ R ∧ s.B i ∩ R = {x} ∧
    ∀ j ∈ s.I, s.Q j ⊆ R → s.Q j ⊆ insert x (s.Q i)

lemma exposed.live_card (hi : i ∈ s.I) (hx : x ∈ s.holes i)
    (h : s.exposed i x R) : #(s.live R) ≤ b := by
  obtain ⟨hx,y,hy,hu⟩ := mem_filter.mp hx
  let T := insert x (s.Q i)
  have hw : s.live R ⊆ s.I := filter_subset _ _
  have ht : (s.live R).image s.Q ⊂ T.powersetCard b := by
    constructor
    · intro U hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact mem_powersetCard.mpr ⟨h.2.2 j (hw hj) (mem_filter.mp hj).2,s.width _ (hw hj)⟩
    intro he
    apply hu
    apply image_mono s.Q hw
    apply he
    apply mem_powersetCard.mpr
    refine ⟨insert_subset_insert _ (erase_subset _ _),?_⟩
    have hn := miss hi hx
    rw [card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),card_erase_of_mem hy,
      s.width _ hi]
    have hh := card_pos.mpr (show (s.Q i).Nonempty from ⟨y,hy⟩)
    rw [s.width _ hi] at hh
    omega
  have hh := card_lt_card ht
  rw [card_image_of_injOn (fun _ hj _ hk e => injective (hw hj) (hw hk) e),
      card_powersetCard,show #T=b+1 by rw [show T=insert x (s.Q i) from rfl,
        card_insert_of_notMem (miss hi hx),s.width _ hi],Nat.choose_succ_self_right] at hh
  omega

lemma exposed.hit (hi : i ∈ s.I) (h : s.exposed i x R) (hj : j ∈ s.I) :
    (s.B j ∩ R).Nonempty := by
  by_cases e : j=i
  · subst j
    rw [h.2.1]
    exact singleton_nonempty x
  obtain ⟨v,hv,hv'⟩ := cross_at hj hi e
  exact ⟨v,mem_inter.mpr ⟨hv,h.1 (mem_insert_of_mem hv')⟩⟩

lemma exposed.gap (hi : i ∈ s.I) (hx : x ∈ s.holes i)
    (h : s.exposed i x R) : 1 ≤ (b+1:ℝ)*(1-s.Z R) := by
  have hs : (s.live R).Nonempty := ⟨i,mem_filter.mpr
    ⟨hi,fun _ hv => h.1 (mem_insert_of_mem hv)⟩⟩
  have hz : (b+1:ℝ)*s.Z R ≤ #(s.live R) := by
    rw [Z_live hs,mul_sum]
    have he (j) (hj : j ∈ s.live R) :
        (b+1:ℝ)*mass #(s.B j ∩ R) #(s.Q j) ≤ 1 := by
      have hj' := (mem_filter.mp hj).1
      have ht := card_pos.mpr (h.hit hi hj')
      have hc : b+1 ≤ (#(s.B j ∩ R)+b).choose b := by
        have hn := Nat.choose_le_choose b (show b+1 ≤ #(s.B j ∩ R)+b by omega)
        rwa [Nat.choose_succ_self_right] at hn
      rw [mass,s.width j hj',← mul_div_assoc,mul_one,div_le_iff₀ (by
        exact_mod_cast (Nat.succ_pos _).trans_le hc),one_mul]
      exact_mod_cast hc
    simpa using sum_le_sum he
  have hb : (↑(#(s.live R)):ℝ) ≤ b := by exact_mod_cast h.live_card hi hx
  linarith

end Sys

end ExactTuza
