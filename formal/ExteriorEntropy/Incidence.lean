import ExteriorEntropy.Bases

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {X : Finset (Dual K V)} {B : ℕ}

def through (s : Finset (Submodule K V)) (x : Dual K V) :=
  s.filter fun H => H ≤ x.ker

def mass (s : Finset (Submodule K V)) (X : Finset (Dual K V)) :=
  ∑ x ∈ X, (through s x).card

variable [FiniteDimensional K V] [Finite K]

lemma mass_by_site (hx : X ⊆ shadow s) :
    mass s X = ∑ H ∈ s, (X ∩ points H).card := by
  have he (H : Submodule K V) : X.filter (fun x => H ≤ x.ker) = X ∩ points H := by
    ext x
    rw [mem_filter,mem_inter,mem_points]
    exact ⟨fun ⟨hu,hh⟩ => ⟨hu,((mem_points ..).mp (shadow_sub s (hx hu))).1,hh⟩,
      fun h => ⟨h.1,h.2.2⟩⟩
  unfold mass through
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro H _
  rw [←card_filter,he]

lemma outside_mass (hs : uniform s r) (hq : 8 ≤ Nat.card K ^ r)
    (hx : X.card ≤ B * Nat.card K ^ r)
    (hn : 2*(4*B)^r ≤ s.card) :
    s.card * Nat.card K^r ≤ 16 * mass s (shadow s \ X) := by
  let t := s.filter fun H => 3 * Nat.card K ^ r ≤ 4 * (X ∩ points H).card
  have hc : t.card ≤ (4*B)^r :=
    rich_upper (s := t) (fun _ h => hs _ (mem_filter.mp h).1) hx
      (fun _ h => (mem_filter.mp h).2)
  have hts : t ⊆ s := filter_subset ..
  have hpoor : s.card ≤ 2*(s \ t).card := by
    have := card_sdiff_add_card_eq_card hts
    omega
  have h (H : Submodule K V) (hH : H ∈ s \ t) :
      Nat.card K^r ≤ 8*((shadow s \ X) ∩ points H).card := by
    obtain ⟨hsH,hnt⟩ := mem_sdiff.mp hH
    have hlt : 4*(X ∩ points H).card < 3*Nat.card K^r :=
      not_le.mp fun hj => hnt (mem_filter.mpr ⟨hsH,hj⟩)
    have ha : points H ⊆ (X ∩ points H) ∪ ((shadow s \ X) ∩ points H) := by
      intro x h
      by_cases hu : x ∈ X
      · exact mem_union_left _ (mem_inter.mpr ⟨hu,h⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨point_sub hsH h,hu⟩,h⟩)
    have hb := (card_le_card ha).trans (card_union_le ..)
    rw [card_points,hs _ hsH] at hb
    omega
  have hu := sum_le_sum h
  rw [←mul_sum,sum_const,smul_eq_mul] at hu
  rw [mass_by_site (sdiff_subset : shadow s \ X ⊆ shadow s)]
  have ha := hu.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset
    (sdiff_subset : s \ t ⊆ s)))
  exact (Nat.mul_le_mul_right _ hpoor).trans (by rw [mul_assoc];omega)

lemma heavy_count (hs : uniform s r) (hn : 0 < s.card) :
    ((shadow s).filter fun x => s.card < 2*(through s x).card).card ≤
      2*Nat.card K^r := by
  let Y := (shadow s).filter fun x => s.card < 2*(through s x).card
  have hm : mass s Y ≤ s.card * (Nat.card K^r - 1) :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans (all_hits hs).le
  have hh : Y.card * s.card ≤ 2*mass s Y := by
    unfold mass
    rw [mul_sum]
    simpa using sum_le_sum (s := Y) (f := fun _ => s.card)
      (g := fun x => 2*(through s x).card) (fun _ h => (mem_filter.mp h).2.le)
  have hv := hm.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  exact Nat.le_of_mul_le_mul_right (hh.trans ((Nat.mul_le_mul_left 2 hv).trans
    (by rw [mul_comm s.card,mul_assoc]))) hn


end ExteriorEntropy
end
