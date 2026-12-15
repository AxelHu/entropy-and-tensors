import DiagonalOverlap.Uniform

/-! One random parity of chunks and one independent offset in each retained chunk. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

abbrev Candidate (m n : ℕ) := Fin m × Fin n
abbrev Choice (m n : ℕ) := Fin 2 × (Fin m → Fin n)

variable {m n : ℕ}

def age (i : Candidate m n) : ℕ := n * i.1.val + i.2.val

def later (i j : Candidate m n) : Prop := age i + n ≤ age j

instance (i j : Candidate m n) : Decidable (later i j) := Nat.decLe _ _

def parity (i : Candidate m n) : Fin 2 := ⟨i.1.val % 2, by omega⟩

def takeAge (i : Candidate m n) (s : Choice m n) : ℝ :=
  hit (parity i) s.1 * hit i.2 (s.2 i.1)

lemma takeAge_values (i : Candidate m n) (s : Choice m n) :
    takeAge i s = 0 ∨ takeAge i s = 1 := by
  rcases hit_values (parity i) s.1 with h|h <;>
    rcases hit_values i.2 (s.2 i.1) with g|g <;> simp [takeAge,h,g]

lemma selected_coordinates (i : Candidate m n) (s : Choice m n) (h : takeAge i s ≠ 0) :
    parity i = s.1 ∧ i.2 = s.2 i.1 := by
  by_contra hh
  by_cases he : parity i = s.1
  · simp [takeAge, hit, show i.2 ≠ s.2 i.1 from fun e => hh ⟨he,e⟩] at h
  simp [takeAge, hit, he] at h

lemma gap {i j : Candidate m n} (h : i.1.val + 2 ≤ j.1.val) : later i j := by
  have e := Nat.mul_le_mul_left n h
  unfold later age
  rw [Nat.mul_add, Nat.mul_two] at e
  omega

theorem disjoint_choices (i j : Candidate m n) (s : Choice m n) (h : i ≠ j)
    (hi : takeAge i s ≠ 0) (hj : takeAge j s ≠ 0) : later i j ∨ later j i := by
  obtain ⟨h1,h2⟩ := selected_coordinates i s hi
  obtain ⟨h3,h4⟩ := selected_coordinates j s hj
  have hc : i.1.val ≠ j.1.val := by
    intro hh
    have he : i.1 = j.1 := Fin.ext hh
    exact h (Prod.ext he (by rw [h2, h4, he]))
  have hp := congrArg Fin.val (h1.trans h3.symm)
  change i.1.val % 2 = j.1.val % 2 at hp
  rcases lt_or_gt_of_ne hc with he|he
  · exact Or.inl (gap (by omega))
  · exact Or.inr (gap (by omega))

variable [NeZero n]

def pickLaw (m n : ℕ) [NeZero n] : Law (Choice m n) :=
  indep (uniform (Fin 2)) (iid (Fin m) (uniform (Fin n)))

theorem takeAge_mean (i : Candidate m n) :
    mean (pickLaw m n) (takeAge i) = (2 * (n : ℝ))⁻¹ := by
  unfold pickLaw takeAge
  rw [mean_factor _ _ (hit (parity i)) (fun z : Fin m → Fin n => hit i.2 (z i.1)), uni_hit, iid_hit]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [mul_inv]

end DiagonalOverlap
