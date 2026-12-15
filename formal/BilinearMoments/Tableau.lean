import BilinearMoments.Charge

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable (A : Submodule K (V →ₗ[K] X)) (P Q : Submodule K X)

def slice : Submodule K (V →ₗ[K] X) where
  carrier := {f | f ∈ A ∧ ∀ x, f x ∈ P}
  add_mem' h g := ⟨add_mem h.1 g.1,fun x => add_mem (h.2 x) (g.2 x)⟩
  zero_mem' := ⟨zero_mem _,fun _ => zero_mem _⟩
  smul_mem' a _ h := ⟨A.smul_mem a h.1,fun x => P.smul_mem a (h.2 x)⟩

lemma slice_bot : slice A ⊥ = ⊥ := by
  apply le_bot_iff.mp
  intro f h
  rw [Submodule.mem_bot]
  apply LinearMap.ext
  intro x
  have h0 := h.2 x
  rw [Submodule.mem_bot] at h0
  exact h0

lemma slice_le : slice A P ≤ A := fun _ h => h.1

lemma slice_mono {P Q : Submodule K X} (h : P ≤ Q) : slice A P ≤ slice A Q :=
  fun _ hf => ⟨hf.1,fun x => h (hf.2 x)⟩

lemma slice_inf : slice A (P ⊓ Q) = slice A P ⊓ slice A Q := by
  exact le_antisymm (le_inf (slice_mono _ inf_le_left) (slice_mono _ inf_le_right))
    (fun _ h => ⟨h.1.1,fun x => ⟨h.1.2 x,h.2.2 x⟩⟩)

variable [FiniteDimensional K V] [FiniteDimensional K X]

lemma slice_smod :
    finrank K (slice A P) + finrank K (slice A Q) ≤
      finrank K (slice A (P ⊓ Q)) + finrank K (slice A (P ⊔ Q)) := by
  have h := Submodule.finrank_mono (show slice A P ⊔ slice A Q ≤ slice A (P ⊔ Q)
    from sup_le (slice_mono A le_sup_left) (slice_mono A le_sup_right))
  rw [slice_inf,← Submodule.finrank_sup_add_finrank_inf_eq,add_comm]
  exact Nat.add_le_add_left h _

variable [Nontrivial X]

def tableau : Lines (Submodule K X) (finrank K X) where
  width P := finrank K P
  size P := finrank K (slice A P)
  hi P := P.finrank_le
  base := ⟨⊥,by simp⟩
  pair := ⟨⊥,⊤,by simp;exact (show 0 < finrank K X from finrank_pos).ne⟩

lemma tableau_runner {P Q : Submodule K X} (j : ℕ) (he : P ≠ Q)
    (hm : (tableau A).width P = (tableau A).width Q) :
    ∃ R S, (tableau A).width R ≠ (tableau A).width P ∧
    (tableau A).line j P + (tableau A).line j Q ≤ (tableau A).line j R + (tableau A).line j S := by
  refine ⟨P ⊓ Q,P ⊔ Q,?_,?_⟩
  · change finrank K P = finrank K Q at hm
    apply (Submodule.finrank_lt_finrank_of_lt (show P ⊓ Q < P from ?_)).ne
    exact lt_of_le_of_ne inf_le_left (fun hh => he
      (Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp hh) hm))
  have hs := slice_smod A P Q
  have hw := P.finrank_sup_add_finrank_inf_eq Q
  have h₀ : (j:ℤ)*(finrank K P + finrank K Q) =
      (j:ℤ)*(finrank K ↥(P ⊔ Q) + finrank K ↥(P ⊓ Q)) := by exact_mod_cast congrArg (j*·) hw.symm
  rw [mul_add,mul_add] at h₀
  simp only [Lines.line,tableau]
  omega

variable [Fintype (Submodule K X)]

def schedule (j : ℕ) : (tableau A).Race j :=
  Classical.choice ((tableau A).race_exists (fun k _ _ => tableau_runner A k) j)


end BilinearMoments
end
