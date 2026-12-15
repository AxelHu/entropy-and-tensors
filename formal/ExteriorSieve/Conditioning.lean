import ExteriorSieve.LabelFrames

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {j n T : ℕ} {H : ι → Submodule K (Fin n → K)}

variable [FiniteDimensional K W] {u : ℕ}

lemma failed_column {x : Fin n → Fin j → W} (i : Fin j)
    (hp : ¬Surjective (frame (sample K x) i)) : short K 1 1 x := by
  let e := fun _ : Fin 1 => i
  let p := (select K W e).comp (sample K x)
  have np : p.range ≠ ⊤ := by
    intro top
    apply hp
    intro w
    obtain ⟨z,hz⟩ := (LinearMap.range_eq_top.mp top) (fun _ => w)
    exact ⟨z,congrFun hz 0⟩
  have h := Submodule.finrank_lt np
  have h' := p.range.finrank_quotient_add_finrank
  exact sample_short (e := e) (fun _ _ _ => Subsingleton.elim _ _) (by
    change 1 ≤ finrank K (_ ⧸ p.range)
    omega)

variable [Finite K] [Finite W]

lemma row_reserve :
    Nat.card (Fin n → Fin j → W) ≤ Nat.card (Full K n W) ^ j +
      Nat.card {x : Fin n → Fin j → W // short K 1 1 x} := by
  haveI : Finite ((Fin n → K) →ₗ[K] W) := Module.finite_of_finite K
  let U := (Fin j → Full K n W) ⊕ {x : Fin n → Fin j → W // short K 1 1 x}
  let decode : U → (Fin n → Fin j → W) := Sum.elim entries Subtype.val
  have sur : Surjective decode := by
    intro x
    by_cases h : ∀ i, Surjective (frame (sample K x) i)
    · refine ⟨.inl (fun i => ⟨_,h i⟩), ?_⟩
      funext t i
      change frame (sample K x) i (Pi.basisFun K (Fin n) t) = x t i
      rw [frame,LinearMap.comp_apply,sample_row]
      rfl
    push Not at h
    obtain ⟨i,hn⟩ := h
    exact ⟨.inr ⟨x,failed_column i hn⟩,rfl⟩
  have c := Nat.card_le_card_of_surjective decode sur
  rw [Nat.card_sum] at c
  simp only [Nat.card_fun,Nat.card_fin] at c ⊢
  exact c

lemma condition_full (hj : j ≤ Nat.card K ^ u) (hn : 1 + u + finrank K W ≤ n) :
    Nat.card (Fin n → Fin j → W) ≤ 2 * Nat.card (Full K n W) ^ j := by
  have s : Nat.card (Fin j) ≤ Nat.card K ^ u := by simpa using hj
  have sc := short_bound (n := n) (W := W) (j := 1) (a := 1) (g := 1)
      s (by simp only [one_mul,mul_one];omega)
  have two : 2 ≤ Nat.card K := by
    letI := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  rw [pow_one] at sc
  have a := (Nat.mul_le_mul_left _ two).trans sc
  have e := row_reserve (K := K) (n := n) (W := W) (j := j)
  omega

end ExteriorSieve
end
