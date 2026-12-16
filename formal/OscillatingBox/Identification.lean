import OscillatingBox.Parameter
import OscillatingBox.Attractor

/-! Identification of the series and uniqueness of the compact fixed set. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma truncations (n : ℕ) : ∑ j ∈ range (n+1), s (exponent j) = approx n := by
  induction n with
  | zero => simp [approx,digit]
  | succ n ih => rw [sum_range_succ,ih,approx_next]

lemma theta_sum : HasSum (fun j => s (exponent j)) θ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => s_nonneg _) _]
  have ht : Tendsto approx atTop (𝓝 θ) := tendsto_atTop_ciSup approx_mono
    ⟨θ, fun _ ⟨i,hi⟩ => hi ▸ approx_le i⟩
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨n,hn⟩ := ht ε hε
  refine ⟨n+1, fun k hk => ?_⟩
  cases k with
  | zero => omega
  | succ k => rw [truncations];exact hn k (by omega)

variable {E : Type*} [MetricSpace E] {f : Letter → E → E} {K L : Set E}

lemma Fixed.inside (h : Fixed f K) (h' : Fixed f L)
    (hc : ∀ d x y, dist (f d x) (f d y) ≤ dist x y / 2) : K ⊆ L := by
  obtain ⟨y,hy⟩ := h'.nonempty
  obtain ⟨R,hR⟩ := h.compact.isBounded.subset_closedBall y
  have ht : ∀ n : ℕ, ∀ x ∈ K, ∃ z ∈ L, dist x z ≤ R * s n := by
    intro n
    induction n with
    | zero =>
      exact fun x hx => ⟨y,hy,by rw [s_zero,mul_one];exact mem_closedBall.mp (hR hx)⟩
    | succ n ih =>
      intro x hx
      obtain ⟨i,u,hu,rfl⟩ := h.peel hx
      obtain ⟨v,hv,hd⟩ := ih u hu
      refine ⟨f i v,h'.step i hv,(hc i u v).trans ?_⟩
      rw [s_add,s_one]
      linarith
  intro x hx
  rw [← h'.compact.isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  have he : Tendsto (fun n => R * s n) atTop (𝓝 0) := by
    simpa using s_tendsto.const_mul R
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  obtain ⟨z,hz,hz'⟩ := ht n x hx
  exact ⟨z,hz,hz'.trans_lt hn⟩

lemma Fixed.unique (h : Fixed f K) (h' : Fixed f L)
    (hc : ∀ d x y, dist (f d x) (f d y) ≤ dist x y / 2) : K = L :=
  Set.Subset.antisymm (h.inside h' hc) (h'.inside h hc)

end OscillatingBox
