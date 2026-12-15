import SpectralResidue.Translate

/-! Removing any finite list of factors which each depend on at most one shift. -/
namespace SpectralResidue
open Finset

variable {S T I : Type*} {K g h : S → T → ℂ}

def SingleAxis (f : S → T → ℂ) : Prop :=
  (∀ s t, ‖f s t‖ ≤ 1) ∧ ((∀ s t t', f s t = f s t') ∨ (∀ s s' t, f s t = f s' t))

lemma Split.mul [Nonempty S] [Nonempty T] (hg : Split K g) (hh : SingleAxis h) :
    Split K (fun s t ↦ g s t * h s t) := by
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  obtain ⟨hn,hleft|hright⟩ := hh
  · let u := Classical.arbitrary T
    refine ⟨fun s ↦ a s * h s u, b, fun s ↦ ?_, hb, fun s t ↦ ?_⟩
    · rw [norm_mul]; exact mul_le_one₀ (ha s) (norm_nonneg _) (hn s u)
    · dsimp only; rw [hg, hleft s t u]; ring
  · let u := Classical.arbitrary S
    refine ⟨a, fun t ↦ b t * h u t, ha, fun t ↦ ?_, fun s t ↦ ?_⟩
    · rw [norm_mul]; exact mul_le_one₀ (hb t) (norm_nonneg _) (hn u t)
    · dsimp only; rw [hg, hright s u t]; ring

lemma Split.mul_prod [Nonempty S] [Nonempty T] (hg : Split K g)
    (idx : Finset I) (f : I → S → T → ℂ) (hf : ∀ i ∈ idx, SingleAxis (f i)) :
    Split K (fun s t ↦ g s t * ∏ i ∈ idx, f i s t) := by
  classical
  induction idx using Finset.induction_on with
  | empty => simpa using hg
  | @insert i idx hi ih =>
    simp_rw [prod_insert hi, ← mul_assoc]
    have h' := (ih fun j hj ↦ hf j (mem_insert_of_mem hj)).mul
      (hf i (mem_insert_self _ _))
    convert h' using 1
    funext s t
    ring

end SpectralResidue
