import FactorialThreshold.Avoid

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable [Finite K] {u : ℕ}

lemma select_slab (hA : cod A = r) (hU : uniform s r)
    (hd : ∀ H ∈ s, cod (A ⊔ H) + u ≤ r) (hn : s.Nonempty) (i : ℕ) (hi : i ≤ u) :
    ∃ (S : Submodule K V) (t : Finset (Submodule K V)),
      A ≤ S ∧ cod S = i ∧ t ⊆ s ∧ s.card ≤ 2^i*t.card ∧
      t.Nonempty ∧ ∀ H ∈ t, H ⊔ S = ⊤ := by
  induction i with
  | zero =>
    have hz : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
    exact ⟨⊤,s,le_top,hz,Subset.refl _,by simp,hn,by simp⟩
  | succ i ih =>
    obtain ⟨S,t,ha,hS,ht,hc,hnt,hgood⟩ := ih (by omega)
    obtain ⟨B,z,ha',hb,hz,hc',ht'⟩ := avoid_one hA (show cod S < u by omega) ha
      (fun _ h => hU _ (ht h)) (fun _ h => hd _ (ht h)) hgood hnt
    refine ⟨B,z,ha',by omega,hz.trans ht,?_,?_,ht'⟩
    · rw [pow_succ,mul_assoc]
      exact hc.trans (Nat.mul_le_mul_left _ hc')
    exact card_pos.mp (by have := card_pos.mpr hnt;omega)

lemma slab (hU : uniform s r) (hA : A ∈ s) (hu : u ≤ r) :
    s.card ≤ Nat.card K ^ ((2*u+4)*finrank K V) ∨
    ∃ (S : Submodule K V) (t : Finset (Submodule K V)),
      A ≤ S ∧ cod S = u ∧ t ⊆ s ∧ s.card ≤ Nat.card K^(u+1)*t.card ∧
      t.Nonempty ∧ ∀ H ∈ t, H ⊔ S = ⊤ := by
  let f := fun H => cod (A ⊔ H) + u ≤ r
  let t := s.filter f
  let t' := s.filter (fun H => ¬f H)
  have ha := hU A hA
  have hr : r ≤ finrank K V := by have := cod_add A;omega
  have h0 : t.card + t'.card = s.card := card_filter_add_card_filter_not _
  by_cases hc : s.card ≤ 2*t.card
  · right
    have hn : t.Nonempty := card_pos.mp (by have := card_pos.mpr (show s.Nonempty from ⟨A,hA⟩);omega)
    obtain ⟨S,z,hB,hS,hz,hz',hn',hp⟩ := select_slab ha
      (fun _ h => hU _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2) hn u le_rfl
    refine ⟨S,z,hB,hS,hz.trans (filter_subset ..),?_,hn',hp⟩
    apply hc.trans
    refine (Nat.mul_le_mul_left 2 hz').trans ?_
    rw [←mul_assoc,←pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (two_field K) _)
  left
  have hu' (H) (h : H ∈ t') : cod (A ⊓ H) ≤ cod A + u := by
    have h1 : ¬cod (A ⊔ H) + u ≤ r := (mem_filter.mp h).2
    have h2 := hU _ (mem_filter.mp h).1
    have h3 := cod_lattice A H
    omega
  have ht' := locator (s := t') (r := r) (u := finrank K V) (g := u) (b := 0)
    (fun _ h => hU _ (mem_filter.mp h).1) A ⊥ bot_le (fun _ _ => bot_le) hu'
    (by have := cod_add (⊥ : Submodule K V);omega) (by omega)
  by_cases hu0 : u = 0
  · have ht : t = s := filter_true_of_mem fun H h => by
      change cod (A ⊔ H) + u ≤ r
      have := cod_antitone (le_sup_left : A ≤ A ⊔ H)
      omega
    rw [ht] at hc
    omega
  refine (show s.card ≤ 2*t'.card by omega).trans ?_
  apply (Nat.mul_le_mul (two_field K) ht').trans
  rw [←pow_succ']
  apply Nat.pow_le_pow_right Nat.card_pos
  nlinarith only [show 0 < u by omega,hu,hr,Nat.mul_le_mul_left u hr]


end FactorialThreshold
end
