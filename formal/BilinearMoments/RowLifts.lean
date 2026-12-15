import BilinearMoments.Rows

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve

variable [Fintype ι] (S : V →ₗ[K] (ι → X))
variable {Y : Type} [AddCommGroup Y] [Module K Y]

lemma singles (a : ι → X) : ∑ i, LinearMap.single K (fun _ => X) i (a i) = a := by
  funext i
  rw [sum_apply]
  simp [sum_pi_single]

lemma row_lift (u : (ι → X) →ₗ[K] V) (hu : u.comp S = LinearMap.id)
    (D : V →ₗ[K] (X ⧸ roof S) →ₗ[K] K) (v : V) (x : X) :
    rows S (stackLift u (roof S).mkQ D) v x = D v ((roof S).mkQ x) := by
  let w := (roof S).mkQ
  have hw (i : ι) : w (S v i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (entry S v i)
  let t (i : ι) := LinearMap.single K (fun _ => X) i
  have he : u (S v) = v := by
    exact congrArg (fun g : V →ₗ[K] V => g v) hu
  change (∑ i, anti (pair D (u.comp (t i)) w) ![S v i,x]) = _
  calc
    _ = ∑ i, D.flip (w x) (u (t i (S v i))) := by
      apply sum_congr rfl
      intro i _
      rw [anti_apply]
      change (D _ (w x) - D _ (w (S v i))) = _
      rw [hw,map_zero,sub_zero]
      rfl
    _ = _ := by
      rw [←map_sum,←map_sum]
      unfold t
      rw [singles,he]
      rfl

lemma injective_lift (u : (ι → X) →ₗ[K] V) (hu : u.comp S = LinearMap.id) :
    Injective ((rows S).comp (stackLift u (roof S).mkQ)) := by
  intro D F eq
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (roof S).mkQ_surjective y
  rw [←row_lift S u hu D,←row_lift S u hu F]
  exact congrFun (congrFun eq v) x

variable [FiniteDimensional K V] [FiniteDimensional K X]

theorem row_rank (hs : Injective S) :
    finrank K V * cod (roof S) ≤ finrank K (rows S).range := by
  obtain ⟨u,hu⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hs)
  have he := LinearMap.finrank_range_of_inj (injective_lift S u hu)
  rw [finrank_linearMap,finrank_linearMap,finrank_self,mul_one] at he
  unfold cod
  rw [←he]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range ..)


end BilinearMoments
end
