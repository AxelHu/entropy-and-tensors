import BlockDescent.Expansion
import BlockDescent.Sieve

/-! Use the same columns for all tests. Their number has constant additive overhead. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


variable {n k : ℕ}

def Hits (φ : Pencil H X Y C) (S : Submodule ℤ X) (T : Submodule ℤ Y)
    (w : Fin k → Fin n → H) : Prop :=
  ∀ x : Fin n → X, (∀ j y, y ∈ T → ∑ i, φ (w j i) (x i) y = 0) → ∀ i, x i ∈ S

lemma congr_column {φ : Pencil H X Y C} {S : Submodule ℤ X} {T : Submodule ℤ Y}
    (z : ZeroOn φ S T) (x : Fin n → X) (h : Fin n → H) :
    column φ T (fun u => Quotient.out (S.mkQ (x u))) h = column φ T x h := by
  ext y
  simp only [column_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : Quotient.out (S.mkQ (x i)) - x i ∈ S :=
    (Submodule.Quotient.eq S).mp (Submodule.Quotient.mk_out (S.mkQ (x i)))
  have h₂ := z (h i) _ h₁ y.val y.property
  simpa only [map_sub,LinearMap.sub_apply,sub_eq_zero] using h₂

variable {ι : Type*} [Finite ι]
    {A B : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    [Finite H] [Finite C] [IsAddCyclic C]

theorem samples (hp : 0 < p) (hq : 0 < q)
    {φ : ∀ i, Pencil H (A i) (B i) C}
    {S : ∀ i, Submodule ℤ (A i)} {T : ∀ i, Submodule ℤ (B i)}
    (opt : ∀ i, Best (φ i) p q (S i) (T i)) :
    ∃ c : ℕ, ∀ n k : ℕ, n * q ≤ k * p →
      ∃ w : Fin (k+c) → Fin n → H, ∀ i, Hits (φ i) (S i) (T i) w := by
  classical
  let D := fun i => (A i ⧸ S i)
  letI : ∀ i, Finite (D i) := fun i => Finite.of_surjective _ (S i).mkQ_surjective
  let c := Nat.card (Σ i, Submodule ℤ (D i))
  refine ⟨c,fun n k hk => ?_⟩
  let e (i : ι) (x : Fin n → D i) := column (φ i) (T i) (fun u => Quotient.out (x u))
  have g (i : ι) (x : Fin n → D i) :
      Nat.card (span ℤ (Set.range x)) ^ p ≤ Nat.card (e i x).range ^ q := by
    have h := expansion (opt i) (fun u => Quotient.out (x u))
    have eq : (fun u => (S i).mkQ (Quotient.out (x u))) = x :=
      funext fun u => Submodule.Quotient.mk_out (x u)
    rw [eq] at h
    exact h
  obtain ⟨w,hw⟩ := sieve hp hq hk (c:=c) Nat.lt_two_pow_self e g
  refine ⟨w,fun i x hx u => (Submodule.Quotient.mk_eq_zero (S i)).mp
    (hw i (fun j => (S i).mkQ (x j)) ?_ u)⟩
  intro j
  unfold e
  rw [congr_column (opt i).zero x (w j)]
  ext y
  exact (column_apply _ _ _ _ _).trans (hx j y.val y.property)

end
end BlockDescent
