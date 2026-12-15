import ExteriorEntropy.Batch
import FactorialThreshold.Pick

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {X : Finset (Dual K V)}

def words (X : Finset (Dual K V)) (H S : Submodule K V) : ℕ → ℕ
  | 0 => if H = S then 1 else 0
  | n+1 => ∑ x ∈ X, words X H (S ⊓ x.ker) n

lemma word_upper (X : Finset (Dual K V)) (s : Finset (Submodule K V))
    (S : Submodule K V) (n : ℕ) :
    ∑ H ∈ s, words X H S n ≤ X.card^n := by
  induction n generalizing S with
  | zero =>
    simp [words, sum_ite_eq']
    split <;> omega
  | succ n ih =>
    simp only [words]
    rw [sum_comm,pow_succ,mul_comm]
    exact (sum_le_sum (s := X) (fun x _ => ih (S ⊓ x.ker))).trans (by simp)

variable [FiniteDimensional K V] [Finite K]

lemma word_lower (hh : cod H = r) (hs : H ≤ S) (hd : cod S + n = r)
    (hx : 3*(Nat.card K)^r ≤ 4*(X ∩ points H).card) :
    (Nat.card K ^ r)^n ≤ 4^n * words X H S n := by
  induction n generalizing S with
  | zero =>
    have he := cod_eq hs (by omega)
    simp [words,he]
  | succ n ih =>
    let F := (X ∩ points H) \ points S
    have hsmall := more_points (two_field K) (show cod S < r by omega)
    have hp : 0 < (Nat.card K)^r := pow_pos Nat.card_pos _
    have hp' : 0 < (Nat.card K)^cod S := pow_pos Nat.card_pos _
    have hF : Nat.card K ^ r ≤ 4*F.card := by
      have h1 := card_le_card (show X ∩ points H ⊆ F ∪ points S from
        fun x h => by by_cases hh : x ∈ points S
                      · exact mem_union_right _ hh
                      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hh⟩))
      have h2 := h1.trans (card_union_le ..)
      rw [card_points] at h2
      omega
    have hi (x : Dual K V) (h : x ∈ F) :
        (Nat.card K ^ r)^n ≤ 4^n * words X H (S ⊓ x.ker) n := by
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h
      obtain ⟨hn,he⟩ := (mem_points ..).mp (mem_inter.mp h1).2
      have hn' : ¬S ≤ x.ker := fun hu => h2 ((mem_points ..).mpr ⟨hn,hu⟩)
      have h3 := cod_lattice S x.ker
      have ht : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
      rw [projects (point_cod hn) hn',point_cod hn,ht] at h3
      exact ih (le_inf hs he) (by omega)
    have hFX : F ⊆ X := sdiff_subset.trans inter_subset_left
    calc
      _ = (Nat.card K ^ r) * (Nat.card K ^ r)^n := pow_succ' ..
      _ ≤ (4*F.card) * (Nat.card K ^ r)^n := Nat.mul_le_mul_right _ hF
      _ = 4 * ∑ _ ∈ F, (Nat.card K ^ r)^n := by simp [mul_assoc]
      _ ≤ 4 * ∑ x ∈ F, 4^n * words X H (S ⊓ x.ker) n :=
            Nat.mul_le_mul_left _ (sum_le_sum hi)
      _ ≤ 4 * ∑ x ∈ X, 4^n * words X H (S ⊓ x.ker) n :=
            Nat.mul_le_mul_left _ (sum_le_sum_of_subset hFX)
      _ = _ := by rw [←mul_sum,words,pow_succ' 4,mul_assoc]


lemma rich_upper {B : ℕ} (hs : uniform s r) (hx : X.card ≤ B*Nat.card K^r)
    (he : ∀ H ∈ s, 3*Nat.card K^r ≤ 4*(X ∩ points H).card) :
    s.card ≤ (4*B)^r := by
  have ht : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos (Nat.card_pos (α := K)) r) r)
  calc
    _ = ∑ _ ∈ s, (Nat.card K^r)^r := by simp
    _ ≤ ∑ H ∈ s, 4^r*words X H ⊤ r := sum_le_sum fun H hH =>
      word_lower (hs H hH) le_top (by rw [ht,zero_add]) (he H hH)
    _ = 4^r * ∑ H ∈ s, words X H ⊤ r := (mul_sum ..).symm
    _ ≤ 4^r * (B * Nat.card K^r)^r :=
      Nat.mul_le_mul_left _ ((word_upper ..).trans (Nat.pow_le_pow_left hx r))
    _ = _ := by rw [mul_pow,mul_pow,mul_assoc]

end ExteriorEntropy
end
