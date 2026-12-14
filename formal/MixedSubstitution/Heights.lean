import MixedSubstitution.RelativeRank

/-! The two nested grids. A coarse block pays once for its ceiling,
and a fine step is charged only for the local filtration length. -/
namespace MixedSubstitution
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil

def profile (p : ℕ) (H K : Submodule ℤ X) (u : ℕ) :=
  K ⊔ H ⊓ depth p u ⊥

variable {H K : Submodule ℤ X} {a b u n v w : ℕ}

lemma profile_mono (h : a ≤ b) : profile p H K a ≤ profile p H K b :=
  sup_le_sup_left (inf_le_inf_left _ (depth_incr _ h)) _

lemma profile_le (h : K ≤ H) : profile p H K u ≤ H := sup_le h inf_le_left

lemma low_order : H ⊓ depth p u ⊥ ≤ profile p H K u := le_sup_right

variable [Finite X]

lemma block_top (hp : p.Prime) (hk : K ≤ H) (hn : ∀ x : X, p^n • x ∈ K) (b : ℕ) :
    ∃ D : Submodule ℤ X, H ⊓ depth p b D ≤ profile p H K b ∧
      cod p D ≤ ((b:ℝ)+n) * dropP p K := by
  obtain ⟨D,hD,e⟩ := prefix_cut hp (profile_le hk) low_order
    (n:=n) (t:=b) (fun x => Submodule.mem_sup_left (hn x))
  exact ⟨D,hD,e.trans (mul_le_mul_of_nonneg_left ((soc_bound _ _).trans
    (drop_anti (show K ≤ profile p H K b from le_sup_left))) (by positivity))⟩

lemma fine_step (hp : p.Prime) (hk : K ≤ H)
    (hn : ∀ x : X, p^n • x ∈ K) (ha : a ≤ b) (hu : u ≤ b) (w : ℕ) :
    ∃ D : Submodule ℤ X,
      profile p H K b ⊓ depth p u D ≤ profile p H K u ⊔ depth p w (profile p H K a) ∧
      w * cod p D ≤ ((u:ℝ)+n) * (cod p (profile p H K a) - cod p (profile p H K b)) := by
  let E := profile p H K b
  let C := profile p H K u ⊔ E ⊓ depth p w (profile p H K a)
  have hc : C ≤ E := sup_le (profile_mono hu) inf_le_left
  have hx : E ⊓ depth p u ⊥ ≤ C :=
    (inf_le_inf_right _ (profile_le hk)).trans (low_order.trans le_sup_left)
  have h : ∀ x : X, p^n • x ∈ C :=
    fun x => Submodule.mem_sup_left (Submodule.mem_sup_left (hn x))
  obtain ⟨D,hD,e⟩ := prefix_cut hp hc hx h
  refine ⟨D,hD.trans (sup_le_sup_left inf_le_right _),?_⟩
  have s := deep_soc (p:=p) (E:=E) (A:=profile p H K a) (C:=C) (w:=w)
    (profile_mono ha) le_sup_right
  calc
    w * cod p D ≤ w * (((u:ℝ)+n) * soc p E C) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = ((u:ℝ)+n) * (w * soc p E C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s (by positivity)

end
end MixedSubstitution
