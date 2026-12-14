import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Abel

/-! # The order-dual six-cross containment in abelian groups

This is the subgroup-lattice input in Khazaei, arXiv:2608.09543,
Theorem 3, used downstream in the sixteen-variable entropy inequality.
No entropy, finiteness, or auxiliary-join lifting is asserted here.
-/

namespace SecretForcing.SixCross

variable {A : Type*} [AddCommGroup A]

def cross (xi xj yi yj : AddSubgroup A) : AddSubgroup A :=
  (xi ⊓ yj) ⊔ (xj ⊓ yi)

theorem containment (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : AddSubgroup A) :
    let q₁₂ := cross x₁ x₂ y₁ y₂
    let q₃₄ := cross x₃ x₄ y₃ y₄
    let q₁₃ := cross x₁ x₃ y₁ y₃
    let q₂₄ := cross x₂ x₄ y₂ y₄
    let q₂₃ := cross x₂ x₃ y₂ y₃
    let c := (q₁₂ ⊓ q₃₄) ⊔ (q₁₃ ⊓ q₂₄)
    let d := (c ⊓ q₂₃) ⊔ (x₄ ⊓ y₁)
    let a := ((x₂ ⊓ y₂) ⊔ (x₃ ⊓ y₃)) ⊔ (x₄ ⊓ y₄)
    d ⊓ y₄ ≤ x₁ ⊔ (y₁ ⊓ a) := by
  dsimp only
  intro v hv
  obtain ⟨u, hu, w, hw, hv_eq⟩ := AddSubgroup.mem_sup.mp hv.1
  obtain ⟨r, hr, s, hs, hu_eq⟩ := AddSubgroup.mem_sup.mp hu.1
  obtain ⟨a₁₂, ha₁₂, b₁₂, hb₁₂, hr₁₂⟩ := AddSubgroup.mem_sup.mp hr.1
  obtain ⟨a₃₄, ha₃₄, b₃₄, hb₃₄, hr₃₄⟩ := AddSubgroup.mem_sup.mp hr.2
  obtain ⟨a₁₃, ha₁₃, b₁₃, hb₁₃, hs₁₃⟩ := AddSubgroup.mem_sup.mp hs.1
  obtain ⟨a₂₄, ha₂₄, b₂₄, hb₂₄, hs₂₄⟩ := AddSubgroup.mem_sup.mp hs.2
  obtain ⟨a₂₃, ha₂₃, b₂₃, hb₂₃, hu₂₃⟩ := AddSubgroup.mem_sup.mp hu.2
  have h₁ : a₁₂ + a₁₃ ∈ x₁ := x₁.add_mem ha₁₂.1 ha₁₃.1
  have h₂ : b₁₂ + b₁₃ + w ∈ y₁ := y₁.add_mem (y₁.add_mem hb₁₂.2 hb₁₃.2) hw.2
  let t₂ := b₁₂ + a₂₄ - a₂₃
  let t₃ := b₁₃ + a₃₄ - b₂₃
  let t₄ := b₃₄ + b₂₄ + w
  have h_t₂ : t₂ = b₂₃ - a₁₂ - b₂₄ := by
    calc
      _ = (a₁₂ + b₁₂) + (a₂₄ + b₂₄) - (a₂₃ + b₂₃) + (b₂₃ - a₁₂ - b₂₄) := by
        dsimp [t₂]
        abel
      _ = _ := by rw [hr₁₂, hs₂₄, hu₂₃, ← hu_eq, sub_self, zero_add]
  have h_t₃ : t₃ = a₂₃ - a₁₃ - b₃₄ := by
    calc
      _ = (a₃₄ + b₃₄) + (a₁₃ + b₁₃) - (a₂₃ + b₂₃) + (a₂₃ - a₁₃ - b₃₄) := by
        dsimp [t₃]
        abel
      _ = _ := by rw [hr₃₄, hs₁₃, hu₂₃, ← hu_eq, sub_self, zero_add]
  have h_t₄ : t₄ = v - a₃₄ - a₂₄ := by
    dsimp [t₄]
    rw [← hv_eq, ← hu_eq, ← hr₃₄, ← hs₂₄]
    abel
  have ht₂ : t₂ ∈ x₂ ⊓ y₂ := by
    refine ⟨x₂.sub_mem (x₂.add_mem hb₁₂.1 ha₂₄.1) ha₂₃.1, ?_⟩
    rw [h_t₂]
    exact y₂.sub_mem (y₂.sub_mem hb₂₃.2 ha₁₂.2) hb₂₄.2
  have ht₃ : t₃ ∈ x₃ ⊓ y₃ := by
    refine ⟨x₃.sub_mem (x₃.add_mem hb₁₃.1 ha₃₄.1) hb₂₃.1, ?_⟩
    rw [h_t₃]
    exact y₃.sub_mem (y₃.sub_mem ha₂₃.2 ha₁₃.2) hb₃₄.2
  have ht₄ : t₄ ∈ x₄ ⊓ y₄ := by
    refine ⟨x₄.add_mem (x₄.add_mem hb₃₄.1 hb₂₄.1) hw.1, ?_⟩
    rw [h_t₄]
    exact y₄.sub_mem (y₄.sub_mem hv.2 ha₃₄.2) ha₂₄.2
  have join_t : t₂ + t₃ + t₄ = b₁₂ + b₁₃ + w := by
    calc
      _ = (a₃₄ + b₃₄) + (a₂₄ + b₂₄) - (a₂₃ + b₂₃) + (b₁₂ + b₁₃ + w) := by
        dsimp [t₂, t₃, t₄]
        abel
      _ = _ := by rw [hr₃₄, hs₂₄, hu₂₃, ← hu_eq, sub_self, zero_add]
  have hj := AddSubgroup.mem_sup.mpr ⟨t₂ + t₃,
    AddSubgroup.mem_sup.mpr ⟨t₂, ht₂, t₃, ht₃, rfl⟩, t₄, ht₄, join_t⟩
  apply AddSubgroup.mem_sup.mpr
  refine ⟨_, h₁, _, ⟨h₂, hj⟩, ?_⟩
  rw [← hv_eq, ← hu_eq, ← hr₁₂, ← hs₁₃]
  abel

end SecretForcing.SixCross
