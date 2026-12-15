import BilinearMoments.Tails

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


namespace Flag
variable {A : Submodule K (V →ₗ[K] X)} (F : Flag A m N)
  [FiniteDimensional K V] [FiniteDimensional K X]

lemma dominates (hm : 0 < m) (j : ℕ) (P : Submodule K X) :
    finrank K (slice A P) ≤ (∑ i ∈ range N, (F.size i - j*F.number i)) + j*finrank K P := by
  have hb := F.best (m*j) P
  rw [mul_assoc,mul_assoc,←mul_add,←mul_add] at hb
  have h₀ := Nat.le_of_mul_le_mul_left hb hm
  rcases le_total (m*j) N with hv|hv
  · have hh := parts F.ht_mono F.wid_mono _ _ j hv
    change F.ht (m*j) + j*F.wid N ≤ F.ht N + j*F.wid (m*j) +
      (∑ i ∈ range N, (F.size i - j*F.number i)) at hh
    unfold ht wid at hh
    rw [F.finish _ le_rfl,slice_bot,finrank_bot,finrank_bot] at hh
    omega
  rw [F.finish _ hv,slice_bot,finrank_bot,finrank_bot] at h₀
  omega

omit [FiniteDimensional K V] [FiniteDimensional K X] in
lemma denominator (i : ℕ) (hi : F.number i ≠ 0) :
    (i:ℝ) ≤ m*F.rate i ∧ m*F.rate i ≤ i+1 := by
  have hi' : 0 < (F.number i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
  have h₁ : (i:ℝ)*F.number i ≤ m*F.size i := by exact_mod_cast (F.bounds i).1
  have h₂ : (m:ℝ)*F.size i ≤ (i+1:ℕ)* (F.number i:ℝ) := by exact_mod_cast (F.bounds i).2
  rw [rate,←mul_div_assoc,le_div_iff₀ hi',div_le_iff₀ hi']
  rw [Nat.cast_succ] at h₂
  exact ⟨h₁,h₂⟩

omit [FiniteDimensional K V] [FiniteDimensional K X] in
lemma ordered {i : ℕ} (hm : 0 < m) (h : i < j) (hi : F.number i ≠ 0) (hj : F.number j ≠ 0) :
    F.rate i ≤ F.rate j := by
  have h₁ := (F.denominator i hi).2
  have h₂ := (F.denominator j hj).1
  have h₃ : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  exact le_of_mul_le_mul_left (h₁.trans (h₃.trans h₂)) (by exact_mod_cast hm : (0:ℝ)<m)

/-- The rounded polygon bound holds for every maximizing flag,
including a mesh that separates every true corner. -/
theorem defect [Finite K] {B : Submodule K (V →ₗ[K] V →ₗ[K] X)}
    (hm : 0 < m) (h : Compatible A B) :
    (finrank K B:ℝ) ≤ (∑ i ∈ range N, F.number i * (F.rate i*(F.rate i-1)/2+1/8)) +
      loss (finrank K X) :=
  slope_bound h _ _ _ _ (fun i _ => F.positive i) (fun i _ => F.mass i) (F.dominates hm)

end Flag


end BilinearMoments
end
