import ProductFlags
open Module Finset Filter Real
open scoped Pointwise Topology

namespace ProductFlagAsymptoticTests
open ProductFlags.Asymptotic

theorem group_limits {G : Type*} [Group G] [DecidableEq G]
    (A B : ℕ→Finset G) (AM : Monotone A) (BM : Monotone B)
    (ac : ∀ n,#(A n)=n) (bc : ∀ n,#(B n)=n)
    {r ε : ℝ} (r1 : 1≤r) (r2 : r≤2) (ep : 0<ε) :
    let d (n : ℕ) := #(A (n+1)*B (n+1))
    ∀ᶠ n : ℕ in atTop,
      1/log 2-ε < (∑ j ∈ Ico 1 n, (d j:ℝ)/((j:ℝ)+1)^2)/log (n:ℝ) ∧
      (∑ j ∈ Ico 1 n, if (d j:ℝ)≤r*((j:ℝ)+1) then 1/((j:ℝ)+1) else 0)/log (n:ℝ)
        < log r/log 2+ε := by
  have h := ProductFlags.group_schedule A B AM BM ac bc
  exact (discrete_mean_eventual h ep).and (discrete_frequency_eventual h r1 r2 ep)

theorem linear_limits {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (A B : ℕ→Submodule K D) (AM : Monotone A) (BM : Monotone B)
    (ac : ∀ n,finrank K (A n)=n) (bc : ∀ n,finrank K (B n)=n)
    {r ε : ℝ} (r1 : 1≤r) (r2 : r≤2) (ep : 0<ε) :
    let d (n : ℕ) := finrank K ↥(A (n+1)*B (n+1))
    ∀ᶠ n : ℕ in atTop,
      1/log 2-ε < (∑ j ∈ Ico 1 n, (d j:ℝ)/((j:ℝ)+1)^2)/log (n:ℝ) ∧
      (∑ j ∈ Ico 1 n, if (d j:ℝ)≤r*((j:ℝ)+1) then 1/((j:ℝ)+1) else 0)/log (n:ℝ)
        < log r/log 2+ε := by
  have h := ProductFlags.linear_schedule A B AM BM ac bc
  exact (discrete_mean_eventual h ep).and (discrete_frequency_eventual h r1 r2 ep)

theorem actual_dyadic_limits {r : ℝ} (r1 : 1≤r) (r2 : r≤2) :
    let d (n : ℕ) : ℕ := 2^(Nat.log 2 n+1)
    Tendsto (fun n : ℕ => (∑ j ∈ Ico 1 n, (d j:ℝ)/((j:ℝ)+1)^2)/log (n:ℝ))
        atTop (𝓝 (1/log 2)) ∧
    Tendsto (fun n : ℕ =>
      (∑ j ∈ Ico 1 n, if (d j:ℝ)≤r*((j:ℝ)+1) then 1/((j:ℝ)+1) else 0)/log (n:ℝ))
        atTop (𝓝 (log r/log 2)) :=
  discrete_dyadic_limits r1 r2

end ProductFlagAsymptoticTests
