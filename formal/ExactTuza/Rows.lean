import ExactTuza.Average

/-! The two portions of a binomial layer give the same mean contribution for a fixed row. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

lemma early_mass {s b j : ℕ} (hj : j ≤ b) :
    (↑(b.choose j):ℝ)*mass s (b-j) = (↑((s+b).choose j):ℝ)*mass s b := by
  have h := Nat.choose_mul (n:=s+b) hj
  rw [show s+b-j = s+(b-j) by omega] at h
  have hp : (0:ℝ) < (s+b).choose b := by exact_mod_cast Nat.choose_pos (by omega)
  have hq : (0:ℝ) < (s+(b-j)).choose (b-j) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold mass
  field_simp
  conv_rhs => rw [mul_comm]
  exact_mod_cast (by rw [mul_comm]; exact h : b.choose j * (s+b).choose b =
    (s+b).choose j * (s+(b-j)).choose (b-j))

lemma late_mass {s b j : ℕ} (hj : b ≤ j) :
    (↑(s.choose (j-b)):ℝ)*mass (j-b) b = (↑((s+b).choose j):ℝ)*mass s b := by
  have h := Nat.choose_mul (n:=s+b) hj
  rw [show s+b-b=s by omega] at h
  have hp : (0:ℝ) < (s+b).choose b := by exact_mod_cast Nat.choose_pos (by omega)
  have hq : (0:ℝ) < j.choose b := by exact_mod_cast Nat.choose_pos hj
  unfold mass
  rw [Nat.sub_add_cancel hj]
  field_simp
  conv_rhs => rw [mul_comm]
  exact_mod_cast (by rw [mul_comm]; exact h.symm : s.choose (j-b) * (s+b).choose b =
    (s+b).choose j * j.choose b)

variable {V : Type} [DecidableEq V] {B Q R : Finset V} {j : ℕ}

def value (B Q R : Finset V) : ℝ :=
  if Q ⊆ R then mass #(B ∩ R) #Q
  else if Disjoint B R then mass #B #(Q \ R) else 0

lemma value_small (h : R ∈ (B ∪ Q).powersetCard j)
    (hj : j < #Q) (hd : Disjoint B Q) :
    value B Q R = if R ⊆ Q then mass #B (#Q-j) else 0 := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp h
  rw [value,if_neg (fun h => hj.not_ge ((card_le_card h).trans_eq he))]
  by_cases hr : R ⊆ Q
  · rw [if_pos hr,if_pos (hd.mono_right hr),card_sdiff_of_subset hr,he]
  rw [if_neg hr,if_neg]
  exact fun h' => hr fun _ hu =>
    (mem_union.mp (hs hu)).resolve_left (disjoint_right.mp h' hu)

lemma value_large (h : R ∈ (B ∪ Q).powersetCard j)
    (hj : #Q ≤ j) (hd : Disjoint B Q) :
    value B Q R = if Q ⊆ R then mass (j - #Q) #Q else 0 := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp h
  by_cases hr : Q ⊆ R
  · have he' : B ∩ R = R \ Q := by
      ext x
      exact ⟨fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,disjoint_left.mp hd (mem_inter.mp h).1⟩,
        fun h => mem_inter.mpr ⟨(mem_union.mp (hs (mem_sdiff.mp h).1)).resolve_right
          (mem_sdiff.mp h).2,(mem_sdiff.mp h).1⟩⟩
    rw [value,if_pos hr,if_pos hr,he',card_sdiff_of_subset hr,he]
  rw [value,if_neg hr,if_neg hr,if_neg]
  intro h'
  have hu : R ⊆ Q := fun _ hv =>
    (mem_union.mp (hs hv)).resolve_left (disjoint_right.mp h' hv)
  exact hr ((eq_of_subset_of_card_le hu (hj.trans_eq he.symm)).symm ▸ Subset.rfl)

end ExactTuza
