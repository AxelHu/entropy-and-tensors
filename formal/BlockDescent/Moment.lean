import BlockDescent.Union

/-! A two-population first-moment estimate. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {Ω ι Z : Type*} [Finite Ω] [Nonempty Ω] [Finite ι] [Finite Z]

omit [Nonempty Ω] in
lemma transpose (P : Z → Ω → Prop) [Fintype Ω] [Fintype Z] :
    ∑ w, Nat.card {z // P z w} = ∑ z, Nat.card {w // P z w} := by
  rw [←Nat.card_sigma,←Nat.card_sigma]
  exact Nat.card_congr {
    toFun := fun a => ⟨a.2.val,a.1,a.2.property⟩
    invFun := fun a => ⟨a.2.val,a.1,a.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

omit [Nonempty Ω] in
lemma count_mean [Fintype Ω] [Nonempty Z] (P : Z → Ω → Prop) {a b : ℕ}
    (h : ∀ z, Nat.card {w // P z w} * a * Nat.card Z ≤ Nat.card Ω * b) :
    (∑ w, Nat.card {z // P z w}) * a ≤ Nat.card Ω * b := by
  letI := Fintype.ofFinite Z
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=Z))
  rw [transpose, sum_mul, sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun z _ => h z)).trans ?_
  simp [Nat.card_eq_fintype_card,mul_comm]

lemma choose_partial {R : ℕ} (hr : 1 < R)
    (X : ι → Type*) [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (P : ∀ i, X i → Ω → Prop) [Nonempty Z] (Q : Z → Ω → Prop)
    (rare : ∀ i x, Nat.card {w // P i x w} * (8 * Nat.card ι) * Nat.card (X i) ≤ Nat.card Ω)
    (wide : ∀ z, Nat.card {w // Q z w} * Nat.card Z ≤ Nat.card Ω * R) :
    ∃ w, (∀ i x, ¬ P i x w) ∧ Nat.card {z // Q z w} + 1 < 2*R := by
  classical
  letI := Fintype.ofFinite Ω
  letI := Fintype.ofFinite ι
  let small (w : Ω) := ∑ i, Nat.card {x // P i x w}
  let big (w : Ω) := Nat.card {z // Q z w}
  have m : (∑ w, small w) * 8 ≤ Nat.card Ω := by
    cases isEmpty_or_nonempty ι with
    | inl h => simp [small]
    | inr h =>
      have v (i : ι) : (∑ w, Nat.card {x // P i x w}) * (8 * Nat.card ι) ≤ Nat.card Ω := by
        simpa using count_mean (P i) (b:=1) (fun x => by simpa using rare i x)
      apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=ι))
      unfold small
      rw [sum_comm,mul_assoc,sum_mul]
      refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => v i)).trans ?_
      simp [Nat.card_eq_fintype_card,mul_comm]
  have M : ∑ w, big w ≤ Nat.card Ω * R := by
    simpa [big] using count_mean Q (a:=1) (b:=R) (fun z => by simpa using wide z)
  by_contra! h
  have all (w : Ω) : 2*R ≤ 2*R*small w + big w + 1 := by
    by_cases z : ∀ i x, ¬ P i x w
    · exact (h w z).trans (by unfold big; omega)
    push Not at z
    obtain ⟨i,x,hx⟩ := z
    have hne : Nonempty {u // P i u w} := ⟨⟨x,hx⟩⟩
    have hpos : 0 < small w := lt_of_lt_of_le (Nat.card_pos (α:={u // P i u w}))
      (single_le_sum (f:=fun j => Nat.card {u // P j u w}) (fun _ _ => Nat.zero_le _) (mem_univ i))
    exact le_trans (Nat.le_mul_of_pos_right _ hpos) (by omega)
  have z := sum_le_sum (s:=univ) fun w _ => all w
  rw [sum_add_distrib,sum_add_distrib,←mul_sum univ small (2*R),sum_const,sum_const,
    card_univ,←Nat.card_eq_fintype_card,smul_eq_mul,smul_eq_mul,mul_one] at z
  have ho := Nat.card_pos (α:=Ω)
  nlinarith [Nat.mul_le_mul_right R m,Nat.mul_le_mul_left (Nat.card Ω) (show 2 ≤ R from hr)]

end
end BlockDescent
