import NullWindow.Weighted

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable [FiniteDimensional K V] [Finite K] {j b l m : ℕ}
    {Y : Sample K V a j l → Family K V} {S : Finset (Sample K V a j l)}

/-- Even after multiplying every sample by q^(m times its exterior defect),
the exceptional mass is at most ja q^(-d). Extra sites may be fixed first;
in fact the family may depend arbitrarily on the sampled packets as long
as it contains them and spans the ambient space. -/
theorem weighted_defect (ha : n = r+a) (hj : j = k+3) (hl : 0 < l)
    (hn : finrank K V = n) (hn' : j*a ≤ n)
    (hP : fee m j a n k + d + 2*(j*a)*l ≤ (n-j*a)*l)
    (hY : ∀ F ∈ S, Realizes F (Y F) r n)
    (hD : ∀ F ∈ S, 0 < prize m n k (Y F)) :
    (∑ F ∈ S, Nat.card K ^ prize m n k (Y F)) * Nat.card K ^ d ≤
       j*a * Nat.card (Sample K V a j l) := by
  have hex (F : Sample K V a j l) : ∃ i, ∀ p, packetLoss (F i) ≤ packetLoss (F p) := by
    obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => packetLoss (F i))
      (show (univ : Finset (Fin l)).Nonempty from ⟨⟨0,hl⟩,mem_univ _⟩)
    exact ⟨i,fun p => hi p (mem_univ _)⟩
  choose i hi using hex
  let f := fun F : Sample K V a j l => packetLoss (F (i F))
  have h1 (F) (hF : F ∈ S) : prize m n k (Y F) ≤ f F * fee m j a n k :=
    defect_reward hn ha hj (hY F hF) (i F) m
  have h2 (F) (hF : F ∈ S) : 0 < f F := Nat.pos_of_mul_pos_right
    ((hD F hF).trans_le (h1 F hF))
  have h3 (F) : f F+a ≤ j*a := loss_upper (by omega) (F (i F))
  let A := fun b => S.filter fun F => f F = b+1
  let w := fun F => Nat.card K ^ prize m n k (Y F)
  have h4 : ∑ b ∈ range (j*a), ∑ F ∈ A b, w F = ∑ F ∈ S, w F := by
    simp only [A,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro F hF
    have hf := h2 F hF
    have ho := h3 F
    rw [sum_eq_single_of_mem (f F-1) (mem_range.mpr (by omega)),if_pos (by omega)]
    intro b _ hb
    rw [if_neg (by omega)]
  rw [←h4,sum_mul,show j*a * Nat.card (Sample K V a j l) =
    ∑ _b ∈ range (j*a), Nat.card (Sample K V a j l) by simp]
  apply sum_le_sum
  intro b _
  by_cases hu : (A b).Nonempty
  · obtain ⟨F,hF⟩ := hu
    have hf := (mem_filter.mp hF).2
    have he := h3 F
    apply weighted_level (b := b+1) (by omega) (by omega) hn hn' hP
    · intro G hG p
      exact (mem_filter.mp hG).2.ge.trans (hi G p)
    · intro G hG
      obtain ⟨hG',he'⟩ := mem_filter.mp hG
      exact (h1 G hG').trans (Nat.mul_le_mul_right _ he'.le)
  rw [not_nonempty_iff_eq_empty.mp hu,sum_empty,zero_mul]
  exact Nat.zero_le _


end NullWindow
end
