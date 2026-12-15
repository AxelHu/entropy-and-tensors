import DiagonalDimension.Posterior
import DiagonalDimension.Kraft

/-! Chain rule, conditioning and data processing for observations of a finite law. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω) (k : Ω → K) (f : Ω → X) (g : Ω → Y)

theorem CE_le : CE μ k f ≤ μ.H f := by
  rw [CE_eq,H_mean,←disintegrate μ k (fun x => -Real.log (prob μ f (f x)))]
  refine mean_le μ fun x hx => kraft (post μ k x) f (prob μ f) (prob_ge μ f) ?_ (prob_sum μ f).le
  exact fun y hy => prob_pos μ f ((post_pos μ k hx).mp hy).1

lemma H_swap : μ.H (finer k f) = μ.H (finer f k) :=
  μ.H_congr fun _ _ => by simp [finer,and_comm]

lemma H_couple : μ.H (finer k f) = μ.H k + CE μ k f := by unfold CE; ring

lemma H_pair_le : μ.H (finer k f) ≤ μ.H k + μ.H f := by
  rw [H_couple]
  exact add_le_add_right (CE_le μ k f) _

lemma H_pair_ge : μ.H k ≤ μ.H (finer k f) :=
  μ.H_mono _ _ fun _ _ he => (Prod.mk.inj he).1

lemma H_pair_ge' : μ.H f ≤ μ.H (finer k f) := by
  rw [H_swap]
  exact H_pair_ge μ f k

lemma CE_chain : CE μ k (finer f g) = CE μ k f + CE μ (finer k f) g := by
  have he : μ.H (finer k (finer f g)) = μ.H (finer (finer k f) g) :=
    μ.H_congr fun _ _ => by simp [finer,and_assoc]
  unfold CE
  rw [he]
  ring

lemma CE_condition : CE μ (finer k f) g ≤ CE μ k g := by
  have hl : CE μ k (finer f g) ≤ CE μ k f + CE μ k g := by
    rw [CE_eq,CE_eq,CE_eq,←mean_add]
    exact mean_mono _ fun x => H_pair_le _ _ _
  rw [CE_chain] at hl
  exact le_of_add_le_add_left hl

lemma CE_pair_le : CE μ k (finer f g) ≤ CE μ k f + CE μ k g := by
  rw [CE_chain]
  exact add_le_add_right (CE_condition _ _ _ _) _

lemma CE_mono (h : ∀ x y, k x = k y → g x = g y → f x = f y) :
    CE μ k f ≤ CE μ k g := by
  unfold CE
  refine sub_le_sub ?_ le_rfl
  refine μ.H_mono _ _ fun x y he => ?_
  exact Prod.ext (Prod.mk.inj he).1 (h _ _ (Prod.mk.inj he).1 (Prod.mk.inj he).2)

lemma CE_coarse (h : ∀ x y, k x = k y → f x = f y) :
    CE μ k g ≤ CE μ f g := by
  have he : CE μ (finer f k) g = CE μ k g := by
    have hh x y : finer f k x = finer f k y ↔ k x = k y := by
      simp only [finer,Prod.mk.injEq]
      exact ⟨fun hp => hp.2,fun hp => ⟨h x y hp,hp⟩⟩
    unfold CE
    rw [μ.H_congr hh]
    congr 1
    exact μ.H_congr fun _ _ => by simp only [finer,Prod.mk.injEq,and_iff_right_of_imp (h _ _)]
  rw [←he]
  exact CE_condition _ _ _ _

lemma CE_trivial : CE μ (fun _ => ()) f = μ.H f := by
  rw [CE,H_const,sub_zero]
  exact μ.H_congr fun _ _ => by simp [finer]

lemma CE_zero (h : ∀ x y, k x = k y → f x = f y) : CE μ k f = 0 := by
  rw [CE,sub_eq_zero]
  exact μ.H_congr fun x y =>
    ⟨fun he => (Prod.mk.inj he).1, fun he => Prod.ext he (h x y he)⟩

lemma H_from {c : ℝ} (h : CE μ k f ≤ c) : μ.H f ≤ μ.H k + c :=
  (H_pair_ge' μ k f).trans (by rw [H_couple]; exact add_le_add_right h _)

end DiagonalDimension
