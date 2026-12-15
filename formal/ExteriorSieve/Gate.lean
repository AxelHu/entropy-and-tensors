import ExteriorSieve.Nullity
import ExteriorSieve.Compare

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι] {s t : Finset ι} {i : ι}
  {r T : ℕ} {H : ι → Submodule K V}

def gate (H : ι → Submodule K V) (h T : ℕ) (t : Finset ι) :=
  t.card < T ∧ Free t H h

omit [Fintype ι] in
lemma gate_down (H : ι → Submodule K V) (h T : ℕ) (st : s ⊆ t)
    (ht : gate H h T t) : gate H h T s :=
  ⟨lt_of_le_of_lt (card_le_card st) ht.1,ht.2.sub st⟩

omit [Fintype ι] in
lemma pass (H : ι → Submodule K V) (h : ℕ) (ht : 0 < T) : gate H h T ∅ :=
  ⟨ht,fun _ u _ _ _ i hi => False.elim (notMem_empty i (u hi))⟩

variable [Finite K] [FiniteDimensional K W] [FiniteDimensional K V]

/-- Finite comparison on arbitrary equal-width Grassmannian families.
This bound does not use moments of the random count at high orders. -/
theorem gate_tv {a b ε : ℝ} (f : Finset ι → ℝ) (hf : ∀ t, |f t| ≤ 1)
    (ha : a = (price K W r (h+1))⁻¹) (ht : 0 < T)
    (hr : ∀ i, cod (H i) = r) (he : 0 ≤ ε)
    (bad : ∀ j < T, ((failures (gate H h T) j).card : ℝ) ≤
      ε * ((Fintype.card ι : ℝ)^j / j.factorial))
    (cost : ∀ i, a * (∑ j, (toll W H (h+1) i j - 1)) ≤ b) :
    |avg (nullLaw W H (h+1)) f - avg (iid ι a) f| ≤
      allowance T (a*Fintype.card ι) ε b := by
  subst a
  have e : 1 ≤ price K W r (h+1) := price_ge
  have l := inv_nonneg.mpr (zero_le_one.trans e)
  exact stopped_tv null_nonneg (iid_nonneg l (inv_le_one_of_one_le₀ e)) l he
    (gate_down H h T) (pass H h ht) (fun t h' => h'.1) bad
    (toll_ge (W := W) (H := H)) cost
    (fun t g => null_direct hr (raise g.2))
    (fun e g => null_more hr g.1.2 (outside (s := e.1) (i := e.2) g))
    (iid_hit _) hf

end ExteriorSieve
end
