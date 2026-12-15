import FactorialThreshold.Locator

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable [Finite K] {u : ℕ}

lemma blocked (hA : cod A = r) (hu : cod S < u) (ha : A ≤ S)
    (hh : cod H = r) (hd : cod (A ⊔ H) + u ≤ r) :
    2 * ((points A).filter fun x => H ⊓ S ≤ x.ker).card ≤ (points A).card := by
  have he : ((points A).filter fun x => H ⊓ S ≤ x.ker) = points (A ⊔ (H ⊓ S)) := by
    ext
    simp only [mem_filter,mem_points,sup_le_iff]
    tauto
  rw [he,card_points,card_points]
  apply more_points (two_field K)
  have h1 := cod_lattice A H
  have h2 := cod_lattice H S
  have h3 := cod_lattice A (H ⊓ S)
  rw [←inf_assoc,inf_eq_left.mpr (inf_le_left.trans ha : A ⊓ H ≤ S)] at h3
  omega

lemma filter_average {X Y : Type} (s : Finset X) (t : Finset Y)
    (p : X → Y → Prop)
    [∀ x, DecidablePred (p x)] [∀ y, DecidablePred (fun x => p x y)]
    (hn : s.Nonempty) (hb : ∀ y ∈ t, 2*(s.filter fun x => p x y).card ≤ s.card) :
    ∃ x ∈ s, 2*(t.filter (p x)).card ≤ t.card := by
  by_contra! he
  have h1 := Finset.sum_lt_sum_of_nonempty hn he
  have h2 := Finset.sum_le_sum hb
  have ht : ∑ x ∈ s, (t.filter (p x)).card =
      ∑ y ∈ t, (s.filter fun x => p x y).card := by
    simp only [card_filter]
    exact sum_comm
  rw [← Finset.mul_sum,ht, sum_const,smul_eq_mul] at h1
  rw [← Finset.mul_sum,sum_const,smul_eq_mul,mul_comm t.card s.card] at h2
  omega

omit [Finite K] in
lemma cut_again (hv : cod B = 1) (he : ¬H ⊓ S ≤ B) (ht : H ⊔ S = ⊤) :
    cod (S ⊓ B) = cod S + 1 ∧ H ⊔ (S ⊓ B) = ⊤ := by
  have hz : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
  have h1 := cod_lattice S B
  have h2 := cod_lattice (H ⊓ S) B
  have h3 := cod_lattice H (S ⊓ B)
  have h4 := cod_lattice H S
  rw [projects hv (show ¬ S ≤ B from fun h => he (inf_le_right.trans h)),hz] at h1
  rw [projects hv he,hz,inf_assoc] at h2
  rw [ht,hz] at h4
  exact ⟨by omega,cod_eq le_top (by omega)⟩

lemma avoid_one (hA : cod A = r) (hu : cod S < u) (ha : A ≤ S)
    (hU : uniform s r) (hd : ∀ H ∈ s, cod (A ⊔ H) + u ≤ r)
    (ht : ∀ H ∈ s, H ⊔ S = ⊤) (hn : s.Nonempty) :
    ∃ (S' : Submodule K V) (t : Finset (Submodule K V)),
      A ≤ S' ∧ cod S' = cod S + 1 ∧ t ⊆ s ∧ s.card ≤ 2*t.card ∧
      ∀ H ∈ t, H ⊔ S' = ⊤ := by
  have hpos : (points A).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_points,hA]
    obtain ⟨H, hH⟩ := hn
    have := hd H hH
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (two_field K))
  obtain ⟨v,hv,hb⟩ := filter_average (points A) s (fun x H => H ⊓ S ≤ x.ker) hpos
    (fun H hH => blocked hA hu ha (hU _ hH) (hd H hH))
  have hv' := (mem_points ..).mp hv
  let t := s.filter fun H => ¬H ⊓ S ≤ v.ker
  have hg : s.card ≤ 2*t.card := by
    have h1 := card_filter_add_card_filter_not (s := s) (fun H => H ⊓ S ≤ v.ker)
    unfold t
    omega
  have hf (H) (hH : H ∈ t) := cut_again (point_cod hv'.1)
    (mem_filter.mp hH).2 (ht _ (mem_filter.mp hH).1)
  obtain ⟨H,hH⟩ := Finset.card_pos.mp (show 0 < t.card by have := card_pos.mpr hn;omega)
  exact ⟨S ⊓ v.ker,t,le_inf ha hv'.2,(hf H hH).1,filter_subset ..,hg,fun U h => (hf U h).2⟩


end FactorialThreshold
end
