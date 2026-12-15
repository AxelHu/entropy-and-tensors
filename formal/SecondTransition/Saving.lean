import SecondTransition.Count

noncomputable section
namespace SecondTransition
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] {ι : Type} {a b c d E n g h t : ℕ}
variable {F P T : Submodule K V} {R L M : Submodule K W} {A : Submodule K Z}

variable [Finite K] [FiniteDimensional K V] {s : Finset (Submodule K V)} {u l : ℕ}

theorem cover_saving (hv : finrank K V = d+u+c) (hc : b+u ≤ cod T)
    (hd : ∀ P ∈ s, finrank K P = d+u) (hr : ∀ P ∈ s, residue T P ≤ u) :
    #s * Nat.card K ^ (b*d) ≤ Nat.card K ^ ((d+u)*c+c+d) := by
  rcases s.eq_empty_or_nonempty with he|⟨P,hp⟩
  · simp [he]
  have hm := hr P hp
  have hn := hd P hp
  unfold residue at hm
  have h1 := Submodule.finrank_mono (show P ⊓ T ≤ T from inf_le_right)
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le (show d ≤ finrank K T by omega)
  have hh := count_cover hv hf hd hr
  refine le_trans (Nat.mul_le_mul_right _ hh) ?_
  rw [← pow_add,show (f+1)*d+c*(u+1)+b*d=d*(f+b)+u*c+c+d by ring,add_mul d u]
  have := cod_add T
  exact Nat.pow_le_pow_right (Nat.card_pos (α := K))
    (by have := Nat.mul_le_mul_left d (show f+b ≤ c by omega);omega)

namespace Columns
variable [FiniteDimensional K W] [FiniteDimensional K Z]

/-- A common exterior gap in the recorded coordinates implies an exponential
saving over free completion, even with an arbitrary common error space. -/
theorem exterior_count {C : Columns K V W (Alt K Z (h+1)) ι}
    {B : Submodule K Z} {F : ι → Submodule K Z} {Y : Submodule K V → Submodule K W}
    (hv : finrank K V = d+u+c) (hp : ∀ P ∈ s, finrank K P = d+u)
    (ha : ∀ P ∈ s, C.supplies (strip B (h+1)) P (Y P))
    (hr : ∀ i, R.map (C.eval i) ≤ strip (F i) (h+1))
    (hd : ∀ i, (cod (B ⊔ F i)).choose (h+1)+a ≤ (cod B).choose (h+1))
    (hE : residue R M ≤ E) (hc : ∀ P ∈ s, residue M (Y P) ≤ l)
    (hw : (b+u)*a+2*E ≤ cod C.kernel*a) (hl : 2*l ≤ u*a) (ha' : 0 < a) :
    #s * Nat.card K ^ (b*d) ≤ Nat.card K ^ ((d+u)*c+c+d) := by
  obtain ⟨T,hT,h₁,h₂⟩ := exterior_cover (X := id) ha hr hd hE hc
  refine cover_saving hv (T := T) ?_ hp (fun P hP => ?_)
  · have he : cod C.kernel = cod T + residue C.kernel T := by
      have h0 := residue_eq C.kernel T
      rw [sup_eq_left.mpr hT] at h0
      have := cod_add C.kernel
      have := cod_add T
      omega
    rw [he,add_mul (cod T)] at hw
    exact Nat.le_of_mul_le_mul_right (by omega) ha'
  exact Nat.le_of_mul_le_mul_right ((h₂ P hP).trans hl) ha'
end Columns


end SecondTransition
end
