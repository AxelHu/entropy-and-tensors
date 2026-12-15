import SteinerMatching.Table
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Finset.Max

/-! A finite-constraint minimum theorem, proved by enlarging the active set.
No compactness of sublevel sets or nondegeneracy is assumed. -/
noncomputable section
open Finset
namespace SteinerMatching
set_option maxHeartbeats 1000000

variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]

/-- A finite collection of weak affine inequalities. -/
structure Poly (I E : Type*) [AddCommGroup E] [Module ℝ E] where
  f : I → E →ₗ[ℝ] ℝ
  b : I → ℝ

namespace Poly
variable (P : Poly I E)

def Feasible (x : E) := ∀ i, P.b i ≤ P.f i x

def Preserves (x v : E) := ∀ i, P.b i = P.f i x → 0 ≤ P.f i v

def active (x : E) := univ.filter fun i => P.b i=P.f i x

@[simp] lemma mem_active (x : E) (i : I) : i ∈ P.active x ↔ P.b i = P.f i x := by
  simp [active]

lemma step {x v : E} (hx : P.Feasible x) (hv : P.Preserves x v)
    (hn : ∃ i, P.f i v < 0) :
    ∃ t : ℝ, 0 < t ∧ P.Feasible (x+t • v) ∧
      ∃ i, P.b i = P.f i (x+t • v) ∧ P.f i v < 0 := by
  let s := univ.filter fun i => P.f i v < 0
  have hs : s.Nonempty := by obtain ⟨i,hi⟩ := hn;exact ⟨i,by simp [s,hi]⟩
  let d := fun i => (P.f i x - P.b i)/(-P.f i v)
  obtain ⟨i,hi,h⟩ := exists_min_image s d hs
  have hv' : P.f i v < 0 := (mem_filter.mp hi).2
  have hlt := (hx i).lt_of_ne fun e => hv'.not_ge (hv i e)
  refine ⟨d i, div_pos (sub_pos.mpr hlt) (neg_pos.mpr hv'),?_,i,?_,hv'⟩
  · intro j
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hj : P.f j v < 0
    · have hd := (le_div_iff₀ (neg_pos.mpr hj)).mp (h j (by simp [s,hj]))
      linarith only [hd]
    exact (hx j).trans (le_add_of_nonneg_right (mul_nonneg
      (div_pos (sub_pos.mpr hlt) (neg_pos.mpr hv')).le (not_lt.mp hj)))
  rw [map_add,map_smul,smul_eq_mul]
  have he : d i * (-P.f i v)=P.f i x-P.b i := div_mul_cancel₀ _ (neg_pos.mpr hv').ne'
  linarith only [he]

lemma small {x v : E} (hx : P.Feasible x) (hv : P.Preserves x v) :
    ∃ t : ℝ, 0 < t ∧ P.Feasible (x+t • v) := by
  by_cases hn : ∃ i, P.f i v < 0
  · obtain ⟨t,ht,hy,_⟩ := P.step hx hv hn;exact ⟨t,ht,hy⟩
  push Not at hn
  refine ⟨1,one_pos,fun i => ?_⟩
  rw [one_smul,map_add];exact (hx i).trans (le_add_of_nonneg_right (hn i))

def pinned (g : E →ₗ[ℝ] ℝ) (x : E) : Prop :=
  P.Feasible x ∧ ∀ y, P.Feasible y → P.active x = P.active y → g x ≤ g y

lemma pin (g : E →ₗ[ℝ] ℝ) {a : ℝ} (ha : ∀ x, P.Feasible x → a ≤ g x)
    {u : E} (hu : P.Feasible u) : ∃ x, P.pinned g x ∧ g x ≤ g u := by
  classical
  let S := univ.filter fun s : Finset I => ∃ x, P.Feasible x ∧ g x ≤ g u ∧ P.active x = s
  have hS : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,u,hu,le_rfl,rfl⟩⟩
  obtain ⟨s,hs,h⟩ := exists_max_image S card hS
  obtain ⟨x,hx,hg,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨x,⟨hx,fun y _ hy => ?_⟩,hg⟩
  by_contra! hn
  let v := y-x
  have he : g v < 0 := by rw [show v=y-x from rfl,map_sub];exact sub_neg.mpr hn
  have hv (i) (hi : P.b i=P.f i x) : P.f i v = 0 := by
    have hj := (P.mem_active y i).mp (hy ▸ (P.mem_active x i).mpr hi)
    rw [show v=y-x from rfl,map_sub,← hi,← hj,sub_self]
  have hf : ∃ i, P.f i v < 0 := by
    by_contra! hall
    let t := (g x-a+1)/(-g v)
    have ht : 0 < t := div_pos (by linarith [ha x hx]) (neg_pos.mpr he)
    have hc : P.Feasible (x+t • v) := fun i => by
      rw [map_add,map_smul,smul_eq_mul]
      exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg ht.le (hall i)))
    have hm := ha _ hc
    rw [map_add,map_smul,smul_eq_mul] at hm
    have heq : t*(-g v)=g x-a+1 := div_mul_cancel₀ _ (neg_pos.mpr he).ne'
    linarith only [heq,hm]
  obtain ⟨t,ht,hp,i,hi,hi'⟩ := P.step hx (fun j hj => (hv j hj).ge) hf
  have hm : g (x+t • v) ≤ g u := by
    rw [map_add,map_smul,smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_neg_of_pos_of_neg ht he).le).trans hg
  apply (h (P.active (x+t • v)) (mem_filter.mpr ⟨mem_univ _,_,hp,hm,rfl⟩)).not_gt
  apply card_lt_card
  refine ssubset_def.mpr ⟨?_,fun hsub => ?_⟩
  · intro j hj
    rw [P.mem_active] at hj ⊢
    rw [map_add,map_smul,hv j hj,smul_zero,add_zero,hj]
  exact hi'.ne (hv i ((P.mem_active _ i).mp (hsub ((P.mem_active _ i).mpr hi))))

lemma minimum (g : E →ₗ[ℝ] ℝ) {a : ℝ} (ha : ∀ x, P.Feasible x → a ≤ g x)
    {u : E} (hu : P.Feasible u) :
    ∃ x, P.Feasible x ∧ ∀ y, P.Feasible y → g x ≤ g y := by
  classical
  let S := {s : Finset I // ∃ x, P.pinned g x ∧ P.active x = s}
  have hx : ∀ s : S, ∃ x, P.pinned g x ∧ P.active x = s.val := fun s => s.property
  choose x hp he using hx
  obtain ⟨u',hu',_⟩ := P.pin g ha hu
  let s₀ : S := ⟨_,u',hu',rfl⟩
  obtain ⟨s,_,hs⟩ := exists_min_image (univ (α:=S)) (fun s => g (x s)) ⟨s₀,mem_univ _⟩
  refine ⟨x s,(hp s).1,fun y hy => ?_⟩
  obtain ⟨z,hz,hzy⟩ := P.pin g ha hy
  let t : S := ⟨_,z,hz,rfl⟩
  exact (hs t (mem_univ _)).trans (((hp t).2 z hz.1 (he t)).trans hzy)

end Poly
end SteinerMatching
