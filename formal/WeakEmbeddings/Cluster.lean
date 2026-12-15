import AffineEmbeddings.Cylinder

/-! Cluster distinct similarities at stopping cuts. Repetitions of a map are free. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F}

/-- At most M different cylinder maps, independently of the scale and centre. -/
def ClusterAt (ψ : A → Sim F) (Y : Set F) (C : ℝ) (M : ℕ) : Prop :=
  ∀ (s : ℝ), 0 < s → ∀ x : F, ∃ T : Finset (Sim F), #T ≤ M ∧
    ∀ v, Cut ψ s v → ∀ y, cyl ψ Y v y → dist y x ≤ C*s → word ψ v ∈ T

def Clusters (ψ : A → Sim F) (Y : Set F) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ M : ℕ, ClusterAt ψ Y C M

lemma clusters_of_unit [FiniteDimensional ℝ F]
    (hu : ∃ M, ∀ (s : ℝ), 0 < s → s < 1 → ∀ x : F,
      ∃ T : Finset (Sim F), #T ≤ M ∧
        ∀ v, Cut ψ s v → ∀ y, cyl ψ Y v y → dist y x ≤ s → word ψ v ∈ T) :
    Clusters ψ Y := by
  obtain ⟨M,hm⟩ := hu
  intro C _
  obtain ⟨S,_,hf,hcov⟩ := (isCompact_closedBall (0:F) C).finite_cover_balls one_pos
  let U := hf.toFinset
  refine ⟨#U*M+1,?_⟩
  intro s hs x
  by_cases he : s < 1
  · choose T ht ht' using fun z : F => hm s hs he (x+s • z)
    refine ⟨U.biUnion T,card_biUnion_le.trans ?_,?_⟩
    · have hh := sum_le_sum (s:=U) (fun z _ => ht z)
      rw [sum_const,smul_eq_mul] at hh
      omega
    intro v hv y hy hd
    have hh : s⁻¹ • (y-x) ∈ Metric.closedBall (0:F) C := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,
        ← dist_eq_norm,inv_mul_le_iff₀ hs,mul_comm]
      exact hd
    obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (hcov hh)
    refine mem_biUnion.mpr ⟨z,hf.mem_toFinset.mpr hz,ht' _ _ hv _ hy ?_⟩
    have h := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz').le hs.le
    rw [dist_eq_norm,← Real.norm_of_nonneg hs.le,← norm_smul,smul_sub,Real.norm_of_nonneg hs.le,
      smul_inv_smul₀ hs.ne',mul_one] at h
    rw [dist_eq_norm,← sub_sub]
    exact h
  refine ⟨{Sim.unit F},by simp,?_⟩
  intro v hv y hy _
  cases v with
  | nil => simp
  | cons i v => exact (he hv.1).elim

lemma Clusters.bound (hc : Clusters ψ Y) (C : ℝ) (hC : 0 < C) :
    ∃ M : ℕ, 0 < M ∧ ClusterAt ψ Y C M := by
  obtain ⟨M,h⟩ := hc C hC
  refine ⟨M+1,by omega,?_⟩
  intro s hs x
  obtain ⟨T,ht,hv⟩ := h s hs x
  exact ⟨T,by omega,hv⟩

end WeakEmbeddings
