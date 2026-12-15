import ExteriorEntropy.High
import ExteriorSieve.Interval

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable [FiniteDimensional K V]

lemma truncate_width (hs : uniform s r) (ha : a < width s) :
    ∃ t ⊆ s, t.Nonempty ∧ a < width t ∧ width t ≤ a+r := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : width (∅ : Finset (Submodule K V)) = 0 := by
      simpa [width,common] using cod_add (⊤ : Submodule K V)
    omega
  | @insert H s hH ih =>
    by_cases h : a < width s
    · obtain ⟨t,ht,hn,hw⟩ := ih (fun _ q => hs _ (mem_insert_of_mem q)) h
      exact ⟨t,ht.trans (subset_insert ..),hn,hw⟩
    refine ⟨insert H s,Subset.refl _,⟨H,mem_insert_self ..⟩,ha,?_⟩
    have h1 := cod_lattice H (common s)
    rw [hs H (mem_insert_self ..)] at h1
    rw [width,common_insert]
    unfold width at h
    omega

lemma link_cost (hs : uniform s r) (hr : 1 < r) (hS : cod S = 1)
    (he : ∀ H ∈ s, H ≤ S) (ha : a*(r-1) < width s) (k : ℕ) :
    a*(r-1).choose (k+1) ≤ volume (reduced S s) (k+1) := by
  have hu := uniform_link hs he
  rw [hS] at hu
  have hw := width_cut s S
  have hv := cod_antitone (le_sup_left : S ≤ S ⊔ common s)
  have hl : a*(r-1) ≤ width (reduced S s) := by omega
  have hh := (Nat.mul_le_mul_right _ hl).trans (baseline hu k)
  rw [mul_comm a,mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (by omega)

variable [Finite K]

lemma large_width (hs : uniform s r)
    (hn : Nat.card K ^ (a*r+r) < s.card) : a < width s := by
  have h1 := kernel_bound (A := common s) (fun H : s => H.val)
    Subtype.val_injective (fun H => common_le H.property)
    (fun H => hs _ H.property)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h1
  by_contra! h
  have h2 : s.card ≤ Nat.card K ^ (width s*r+r) :=
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos Nat.card_pos _)) h1
  exact hn.not_ge (h2.trans (Nat.pow_le_pow_right Nat.card_pos
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)))

end ExteriorEntropy
end
