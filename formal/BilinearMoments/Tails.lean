import BilinearMoments.Filtration

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


/-- A tail is no bigger than the sum of its positive pieces. -/
lemma parts {f g : ℕ → ℕ} (hf : Antitone f) (hg : Antitone g)
    (v N j : ℕ) (h : v ≤ N) :
    f v + j*g N ≤ f N + j*g v +
      ∑ i ∈ range N, ((f i - f (i+1)) - j*(g i - g (i+1))) := by
  induction N, h using Nat.le_induction with
  | base => omega
  | succ N hn ih =>
    rw [sum_range_succ]
    have h₁ := hf (Nat.le_succ N)
    have h₂ := Nat.mul_le_mul_left j (hg (Nat.le_succ N))
    rw [Nat.mul_sub]
    simp only [Nat.succ_eq_add_one] at *
    omega

lemma total_parts {f : ℕ → ℕ} (hf : Antitone f) (N : ℕ) :
    ∑ i ∈ range N, (f i - f (i+1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih]
    have h₁ := hf (Nat.le_succ N)
    have h₂ := hf (Nat.zero_le N)
    simp only [Nat.succ_eq_add_one] at *
    omega

namespace Flag
variable {A : Submodule K (V →ₗ[K] X)} (F : Flag A m N)
  [FiniteDimensional K V] [FiniteDimensional K X]

lemma total_number : ∑ i ∈ range N, F.number i = finrank K X := by
  have cert := total_parts F.wid_mono N
  rw [wid,wid,F.start,F.finish _ le_rfl,finrank_top,finrank_bot,Nat.sub_zero] at cert
  exact cert

lemma total_size : ∑ i ∈ range N, F.size i = finrank K A := by
  have cert := total_parts F.ht_mono N
  rw [ht,ht,F.start,F.finish _ le_rfl,slice_top,slice_bot,finrank_bot,Nat.sub_zero] at cert
  exact cert

end Flag


end BilinearMoments
end
