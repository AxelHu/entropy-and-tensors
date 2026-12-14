import TwinFiltration.Shield
import TwinFiltration.Reverse

/-! Combining the opposite sweeps at one scale. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

def strong (p m t r : ℕ) (U : Submodule ℤ X) :=
  depth p (t-r) (U.map (scale p (2*m)))

def high (p m d : ℕ) (U : Submodule ℤ X) :=
  depth p m U ⊔ LinearMap.range (scale p d)

def offset (e : ℕ) := 2*(e-1)

structure Wide (p u m t e : ℕ) (U : Submodule ℤ X) (x y : X) : Prop where
  agree : p^t • (p^(offset e) • x) = p^t • y
  hi : y ∈ high p m (32*(u*e)) U
  low : y ∈ strong p (u*m) t (12*(u*e)) U

lemma one_scale [Finite X] (hp : p.Prime) (U : Submodule ℤ X) {u e m : ℕ}
    (hu : 0 < u) (he : 0 < e) (hem : e ≤ m) :
    ∃ K ≤ U, cod p K - cod p U ≤ 2700 * (u:ℝ)^2 * m * dropP p (depth p m U) ∧
      ∀ t ≤ 32*(u*m), 16*(u*m) ≤ t → ∀ x : X, p^t • x ∈ K →
        ∃ y, Wide p u m t e U x y := by
  let A := depth p m U
  let H := high p m (32*(u*e)) U
  have uh : U ≤ H := fun _ hx => Submodule.mem_sup_left (U.nsmul_mem hx _)
  obtain ⟨D,cD,d⟩ := trim_high hp A (e-1) (32*(u*m)) (32*(u*e))
  obtain ⟨P,pu,cP,h⟩ := shield hp uh (u*m) (12*(u*e)) (e-1) (32*(u*m))
  refine ⟨D ⊓ P,inf_le_right.trans pu,?_,?_⟩
  · have ep : (0:ℝ) < e := by exact_mod_cast he
    have up : (1:ℝ) ≤ u := by exact_mod_cast hu
    have um : m ≤ u*m := Nat.le_mul_of_pos_left m hu
    have hm : (u:ℝ)*e ≤ u*m := by exact_mod_cast Nat.mul_le_mul_left u hem
    have ec : (↑(e-1:ℕ):ℝ)+1=e := by rw [←Nat.cast_succ,show (e-1).succ = e by omega]
    rw [ec] at cD cP
    have cP' := cP.trans (mul_le_mul_of_nonneg_left
      (drop_anti (p:=p) (depth_incr U um)) (by positivity))
    push_cast at cD cP'
    have b : (32*((u:ℝ)*m)+32*(u*e))*(32*(u*e)) +
        ((32*(u*m)+(3*(u*m)+12*(u*e)))*(12*(u*e))+e*(3*(u*m)+12*(u*e))) ≤
        e*(2700*u^2*m) := by
      have l := mul_le_mul_of_nonneg_right up ep.le
      rw [one_mul] at l
      linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (u:ℝ)*e by positivity),
        mul_le_mul_of_nonneg_right l (show 0 ≤ (u:ℝ)*e by positivity),
        mul_le_mul_of_nonneg_right l (show 0 ≤ (u:ℝ)*m by positivity),
        show 0 ≤ (u:ℝ)^2*m*e by positivity]
    apply le_of_mul_le_mul_left _ ep
    have g := mul_le_mul_of_nonneg_left (cod_inf (p:=p) D P) ep.le
    change _ ≤ _ * (2700 * (u:ℝ)^2 * m * dropP p A)
    change _ ≤ _ * dropP p A at cP'
    linarith [mul_le_mul_of_nonneg_right b (drop_nonneg (p:=p) A)]
  have ue := Nat.mul_le_mul_left u hem
  intro t ht h₀ x xt
  obtain ⟨x₀,hx₀,a⟩ := d t ht x xt.1
  have x₀t : p^t • x₀ ∈ P := by rw [←a,smul_comm];exact P.nsmul_mem xt.2 _
  obtain ⟨y,hy,eq,ys⟩ := h t ht (by omega) _ hx₀ x₀t
  refine ⟨y,?_,hy,ys⟩
  rw [offset,two_mul,pow_add,mul_smul,smul_comm (p^t),a,smul_comm,eq]

end
end TwinFiltration
