import TwinFiltration.Tower
import LayerPacking.Complete

/-! The rank charges for the outer dyadic bands telescope across
the elementary divisors of the original quotient. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable [Finite X]

lemma charge (U : Submodule ℤ X) (m : ℕ) :
    (m:ℝ) * dropP p (depth p m U) ≤
      2 * (cod p (depth p (m/2) U) - cod p (depth p m U)) := by
  have he := (scales (p:=p) (depth p (m/2) U) (m-m/2)).1
  rw [←depth_add,Nat.add_sub_of_le (show m/2 ≤ m by omega)] at he
  have h : (m:ℝ) ≤ 2*((m-m/2:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*(m-m/2) by omega)
  linarith [mul_le_mul_of_nonneg_right h (drop_nonneg (p:=p) (depth p m U))]

lemma collect_all (hp : p.Prime) (U : Submodule ℤ X) {u : ℕ} (hu : 0 < u) (q : ℕ) :
    ∃ K ≤ U, cod p K - cod p U ≤
      5600 * (q:ℝ) * (u:ℝ)^2 * (cod p U - cod p (depth p (2^q/2) U)) ∧
      ∀ n < q, ∀ t ≤ 32*(u*2^n), 16*(u*2^n) ≤ t → ∀ x : X, p^t • x ∈ K →
        Series p u (2^n) t n U x := by
  induction q with
  | zero =>
    refine ⟨U,le_rfl,by simp,?_⟩
    intro n hn;omega
  | succ q ih =>
    obtain ⟨D,du,cd,hd⟩ := ih
    obtain ⟨P,pu,cp,hp'⟩ := tower_cut hp U hu (rfl : 2^q=2^q)
    refine ⟨D ⊓ P,inf_le_left.trans du,?_,?_⟩
    · have uc := cod_anti (p:=p) (show U ≤ depth p (2^q/2) U
        from fun _ hx => U.nsmul_mem hx _)
      have h := mul_le_mul_of_nonneg_left (charge (p:=p) U (2^q))
        (show 0 ≤ ((q:ℝ)+1)*(u:ℝ)^2 by positivity)
      have ru := mul_le_mul_of_nonneg_left (sub_nonneg.mpr uc)
        (show 0 ≤ (↑u:ℝ)^2 by positivity)
      rw [pow_succ 2 q,Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.cast_succ]
      linarith [cod_mod (p:=p) du pu]
    intro n hn t ht h₀ x hx
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|h
    · exact hp' t ht h₀ x hx.2
    · exact hd n h t ht h₀ x hx.1

lemma family (hp : p.Prime) (U : Submodule ℤ X) (q : ℕ) :
    ∃ K : Submodule ℤ X, cod p K ≤ (1+5600*(q:ℝ))*cod p U ∧
      ∀ n < q, ∀ t ≤ 32*2^n, 16*2^n ≤ t → ∀ x : X, p^t • x ∈ K →
        Tower p (2^n) t n U x := by
  obtain ⟨K,_,c,e⟩ := collect_all hp U (u:=1) (by decide) q
  simp only [one_mul,Nat.cast_one,one_pow,mul_one] at c e
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (cod_nonneg (p:=p) (depth p (2^q/2) U))
  exact ⟨K,by linarith,fun n hn t ht h₀ x hx => trilinear_series (e n hn t ht h₀ x hx)⟩

lemma octave {q t : ℕ} (ht : 16 ≤ t) (h : t < 16*2^q) :
    ∃ n < q, t ≤ 32*2^n ∧ 16*2^n ≤ t := by
  induction q with
  | zero => simp at h;omega
  | succ q ih =>
    by_cases e : t < 16*2^q
    · obtain ⟨n,hn,hs⟩ := ih e
      exact ⟨n,by omega,hs⟩
    rw [pow_succ] at h
    exact ⟨q,by omega,by omega,by omega⟩

end
end TwinFiltration
