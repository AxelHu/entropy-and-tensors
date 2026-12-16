import PowerCrust.Set3

/-! A finite packing bound for every Lipschitz observable. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section
open Classical in
lemma packing (n : ℕ) (f : E → ℝ) (L : ℝ) (hL : 0 < L)
    (hf : ∀ x y, |f x - f y| ≤ L * dist x y)
    (P : Finset ℝ) (hp : ∀ t ∈ P, ∃ z ∈ K, f z = t)
    (hs : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → L*(1/8)^n < |t-u|) : P.card ≤ 2^n := by
  induction n generalizing f L P with
  | zero =>
    rw [pow_zero]
    refine card_le_one.mpr ?_
    intro t ht u hu
    by_contra h
    obtain ⟨x,hx,rfl⟩ := hp _ ht
    obtain ⟨y,hy,rfl⟩ := hp _ hu
    have hi := hs _ ht _ hu h
    have he : dist x y ≤ 1 := by
      have a := K_sub hx
      have b := K_sub hy
      simp only [cube, Set.mem_setOf_eq] at a b
      rw [bound]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    rw [pow_zero,mul_one] at hi
    exact (hi.not_ge ((hf _ _).trans (mul_le_of_le_one_right hL.le he)))
  | succ n ih =>
    let S := fun g : E → E => {t ∈ P | ∃ z ∈ K, f (g z) = t}
    have hsub : P ⊆ S F ∪ S G := by
      intro t ht
      obtain ⟨x,hx,e⟩ := hp _ ht
      rw [K_invariant] at hx
      rcases hx with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,z,hz,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht,z,hz,e⟩)
    have hclaim (g : E → E) (hg : ∀ x y, dist (g x) (g y) ≤ dist x y / 8) :
        (S g).card ≤ 2^n := by
      apply ih (fun z => f (g z)) (L/8) (by positivity)
      · intro x y
        exact (hf _ _).trans ((mul_le_mul_of_nonneg_left (hg x y) hL.le).trans_eq (by ring))
      · exact fun t ht => (mem_filter.mp ht).2
      · intro t ht u hu h
        apply lt_of_eq_of_lt _ (hs _ (mem_filter.mp ht).1 _ (mem_filter.mp hu).1 h)
        rw [pow_succ]; ring
    calc
      _ ≤ (S F ∪ S G).card := card_le_card hsub
      _ ≤ (S F).card + (S G).card := card_union_le _ _
      _ ≤ 2^n + 2^n := Nat.add_le_add (hclaim F F_contract) (hclaim G G_contract)
      _ = _ := by ring
end

end PowerCrust
