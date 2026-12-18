import ProductFlags

open Finset Module Filter Real
open scoped Pointwise Topology

namespace ProductFlags.StabilityStatement

theorem dyadicGroupEquality {G : Type*} [Group G] [DecidableEq G]
    (A B : ℕ→Finset G) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n,(A n).card=n) (bb : ∀ n,(B n).card=n)
    (unbound : let d := fun n => (A (n+1)*B (n+1)).card
      ∀ m : ℕ,∃ k≥m, integrated d (2^k)=minimal (2^k)) :
    ∃ (x y : G) (H : ℕ→Subgroup G), Monotone H ∧ ∀ j,
      (((A (2^j)).image (x*·):Finset G):Set G)=(H j:Set G) ∧
      (((B (2^j)).image (·*y):Finset G):Set G)=(H j:Set G) :=
  Chains.group_chain A B ha hb aa bb unbound

theorem dyadicLinearEquality {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (A B : ℕ→Submodule K D) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n,finrank K (A n)=n) (bb : ∀ n,finrank K (B n)=n)
    (unbound : let d := fun n => finrank K ↥(A (n+1)*B (n+1))
      ∀ m : ℕ,∃ k≥m, integrated d (2^k)=minimal (2^k)) :
    ∃ (x y : D) (H : ℕ→Subfield D), x≠0 ∧ y≠0 ∧ Monotone H ∧ ∀ j,
      ((A (2^j)).map (LinearMap.mulLeft K x):Set D)=(H j:Set D) ∧
      ((B (2^j)).map (LinearMap.mulRight K y):Set D)=(H j:Set D) ∧
      ∀ k : K,algebraMap K D k∈H j :=
  Chains.linear_chain A B ha hb aa bb unbound

theorem nearOptimalPlateaus {d : ℕ→ℕ} (sched : Schedule d) (N : ℕ→ℕ)
    (large : ∀ᶠ n in atTop,1 < N n)
    (mean : Tendsto (fun n => integrated d (N n)/log (N n:ℝ)) atTop (𝓝 (1/log 2)))
    (ε η : ℝ) (ep : 0 < ε) (hp : 0 < η) :
    ∀ᶠ n in atTop,∃ rs, StabilityGap.Chain d (N n) rs ∧
      StabilityGap.badLength ε rs/log (N n:ℝ) ≤ η :=
  StabilityGap.near_optimal sched N large mean ε η ep hp

end ProductFlags.StabilityStatement
