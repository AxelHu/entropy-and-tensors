import GuardedDuality.Alphabet

/-! # Entropy access equations from permutations of coins -/
namespace GuardedDuality.Channel
open SecretForcing
open scoped Classical
noncomputable section

variable {Ω α K : Type} [Fintype Ω] [Fintype K] [Nontrivial K] [Nonempty Ω]
  {f : Shares α K Ω} {d : α} {S : Set α}

theorem Reads.zero (h : Reads f S) (hd : f d = Setoid.ker Prod.fst) :
    (rank f).c {d} S = 0 := by
  have m (x : K × Ω) : (uniform _).mass (letter f) ({d} ∪ S) x =
      (uniform _).mass (letter f) S x := by
    apply Finset.sum_congr rfl
    intro y _
    apply if_congr _ rfl rfl
    rw [matching,matching]
    refine ⟨fun a => a.sub Set.subset_union_right, fun a i hi => ?_⟩
    rcases hi with hi | hi
    · rw [Set.mem_singleton_iff.mp hi,hd]
      exact h x y a
    · exact a i hi
  unfold Rank.c rank Law.H
  simp only [m,sub_self]

private theorem Hides.factor (h : Hides f S) (hd : f d = Setoid.ker Prod.fst)
    (x : K × Ω) : (uniform _).mass (letter f) S x =
      Fintype.card K * (uniform _).mass (letter f) ({d} ∪ S) x := by
  let F (e : K) (y : Ω) := if Agree f S x (e,y) then (uniform (K × Ω)).p x else 0
  have a (e : K) : (∑ y, F e y) = ∑ y, F x.1 y := by
    obtain ⟨π,p⟩ := h x.1 e
    rw [← Equiv.sum_comp π (F e)]
    apply Finset.sum_congr rfl
    intro y _
    apply if_congr _ rfl rfl
    constructor
    · intro t i hi
      exact (f i).trans (t i hi) ((f i).symm (p y i hi))
    · intro t i hi
      exact (f i).trans (t i hi) (p y i hi)
  have u : (uniform _).mass (letter f) S x = ∑ e, ∑ y, F e y := by
    unfold Law.mass
    rw [Fintype.sum_prod_type]
    simp only [matching,F,uniform]
  have v : (uniform _).mass (letter f) ({d} ∪ S) x = ∑ y, F x.1 y := by
    unfold Law.mass
    rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _)]
    · apply Finset.sum_congr rfl
      intro y _
      apply if_congr _ rfl rfl
      rw [matching]
      refine ⟨fun a => a.sub Set.subset_union_right, fun a i hi => ?_⟩
      rcases hi with hi | hi
      · rw [Set.mem_singleton_iff.mp hi,hd]; rfl
      · exact a i hi
    · intro e _ ne
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro b
      have p := (matching _ _ _ _).mp b d (Or.inl rfl)
      rw [hd] at p
      exact ne (Eq.symm p)
  rw [u,v]
  simpa using Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => a e)

theorem Hides.one (h : Hides f S) (hd : f d = Setoid.ker Prod.fst) :
    (rank f).c {d} S = 1 := by
  have z : (uniform _).H (letter f) ({d} ∪ S) - (uniform _).H (letter f) S =
      Real.log (Fintype.card K) := by
    unfold Law.H
    rw [← Finset.sum_sub_distrib]
    conv_rhs => rw [← one_mul (Real.log _),← (uniform (K × Ω)).total,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [h.factor hd x,Real.log_mul (by positivity) ((uniform _).live _ _ _).ne']
    ring
  unfold Rank.c rank
  dsimp only
  rw [← sub_div,z,div_self (Real.log_pos (field_many K)).ne']

end
end GuardedDuality.Channel
