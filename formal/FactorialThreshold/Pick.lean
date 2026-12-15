import FactorialThreshold.Spread

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable [Finite K]

lemma all_hits (hr : uniform s r) :
    ∑ v ∈ shadow s, (s.filter (fun H => H ≤ v.ker)).card =
      s.card * (Nat.card K ^ r - 1) := by
  have h1 (H : Submodule K V) (hH : H ∈ s) :
      ((shadow s).filter fun v => H ≤ v.ker) = points H := by
    ext v
    constructor
    · intro hv
      obtain ⟨hs,hv⟩ := mem_filter.mp hv
      exact (mem_points ..).mpr ⟨((mem_points ..).mp (shadow_sub s hs)).1,hv⟩
    · intro hv
      exact mem_filter.mpr ⟨point_sub hH hv,((mem_points ..).mp hv).2⟩
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine (sum_congr (s₁ := s) (s₂ := s) (g := fun _ => Nat.card K ^ r - 1)
    rfl ?_).trans (by simp)
  intro H hH
  rw [←Finset.card_filter,h1 H hH,card_points,hr H hH]

lemma pick (hr : uniform s r) (hp : 0 < r) (hc : 1 < s.card) :
    ∃ (S H : Submodule K V) (t : Finset (Submodule K V)),
      cod S = 1 ∧ H ∈ s ∧ H ≤ S ∧ t ⊆ s ∧ (∀ U ∈ t, ¬U ≤ S) ∧
      t.card < s.card ∧ s.card ≤ 3*t.card ∧
      width s*s.card ≤ width s*t.card + r*s.card := by
  let D := Nat.card K ^ r - 1
  have hd : 0 < D := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (two_field K))
  have h2 := spread_two hr hc
  have hw := spread hr
  have hn : (shadow s).Nonempty := Finset.card_pos.mp (by unfold D at hd;omega)
  obtain ⟨v,hv,hle⟩ := Finset.exists_min_image (shadow s)
    (fun x => (s.filter fun H => H ≤ x.ker).card) hn
  obtain ⟨H,hH,hvH⟩ := mem_biUnion.mp hv
  obtain ⟨hv0,hH'⟩ := (mem_points ..).mp hvH
  let t := s.filter (fun H => ¬H ≤ v.ker)
  let b := (s.filter fun H => H ≤ v.ker).card
  have hb : b > 0 := card_pos.mpr ⟨H,mem_filter.mpr ⟨hH,hH'⟩⟩
  have hb' : b + t.card = s.card := card_filter_add_card_filter_not (fun H => H ≤ v.ker)
  have hmain : (shadow s).card * b ≤ s.card * D := by
    rw [show s.card * D = _ from (all_hits hr).symm]
    simpa [b] using sum_le_sum hle
  have h3 : 3*b ≤ 2*s.card := by
    apply Nat.le_of_mul_le_mul_right _ hd
    nlinarith only [hmain,Nat.mul_le_mul_right b h2]
  have h4 : width s*b ≤ r*s.card := by
    apply Nat.le_of_mul_le_mul_right _ hd
    nlinarith only [Nat.mul_le_mul_left r hmain,Nat.mul_le_mul_right b hw]
  exact ⟨v.ker,H,t,point_cod hv0,hH,hH',filter_subset _ _,
    fun _ h => (mem_filter.mp h).2,by omega,by omega,
    by nlinarith only [congrArg (width s * ·) hb',h4]⟩


end FactorialThreshold
end
