import TwinFiltration.Channel
import TwinFiltration.Chain

/-! One channel per input, simultaneously for all forms and target groups. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  {W : Type*} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution

lemma band (hu : 0 < u) (ht : 16*u ≤ t) :
    ∃ n : ℕ, 16*(u*2^n) ≤ t ∧ t ≤ 32*(u*2^n) := by
  have h : 16 ≤ t/u := (Nat.le_div_iff_mul_le hu).mpr ht
  have h₀ : t/u < 16*2^(t/u) := by linarith [Nat.lt_two_pow_self (n:=t/u)]
  obtain ⟨n,_,h₁,hlo⟩ := octave h h₀
  by_cases hi : t ≤ 32*(u*2^n)
  · exact ⟨n,by rw [mul_comm u,←mul_assoc];exact (Nat.le_div_iff_mul_le hu).mp hlo,hi⟩
  have hd : 32 * 2^n ≤ t/u := (Nat.le_div_iff_mul_le hu).mpr (by nlinarith)
  refine ⟨n+1,?_,?_⟩
  · rw [pow_succ];nlinarith
  have h₂ := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_of_le h₁)
  have h₃ : 0 < u*2^n := by positivity
  rw [pow_succ];nlinarith [Nat.le_mul_of_pos_right u (show 0 < 2^n by positivity)]

theorem vanish_at (hz : Vanishes T U) (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    {K : ∀ i, Submodule ℤ (X i)} (hc : ∀ i, Channel p u (U i) (K i))
    (hx : ∀ i, p^t • x i ∈ K i) : p^t • T x = 0 := by
  rcases lt_or_ge t (16*u) with ht|ht
  · classical
    choose y hy e using fun i => (hc i).2.1 t ht (x i) (hx i)
    rw [plain T _ e,hz _ hy,smul_zero]
  obtain ⟨n,h₀,h₁⟩ := band hu ht
  exact zero hz hu hk (m:=2^n) (n:=n) rfl h₀ h₁ (fun i => (hc i).2.2 n t h₁ h₀ _ (hx i))

end
end TwinFiltration.Tensor
