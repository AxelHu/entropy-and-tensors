import TwinFiltration.Sweep
import SlidingPencil.Divisible

/-! Descending layer heights. Multiplication by a short power
allows removal of all short factors in each new restriction. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable [Finite X]

lemma reverse_sweep (hp : p.Prime) (H : Submodule ℤ X) {d : ℕ}
    (hd : ∀ x : X, p^d • x ∈ H) (N j : ℕ) :
    ∃ K : Submodule ℤ X, ((j:ℝ)+1) * cod p K ≤ (N+d : ℕ) * cod p H ∧
      ∀ t ≤ N, ∀ x : X, p^t • x ∈ K →
        ∃ y ∈ H, p^t • (p^j • x) = p^t • y := by
  let E : ℕ → Submodule ℤ X := fun _ => ⊤
  let k := fun i : ℕ => N-i
  have hR : ∀ i, (⊤ : Submodule ℤ X) ≤ depth p (k i) ⊤ :=
    fun _ _ _ => Submodule.mem_top
  have hB : ∀ i, ∀ x ∈ (⊤ : Submodule ℤ X),
      p^(N+d) • x ∈ (E i ⊓ H : Submodule ℤ X).map (scale p (k i)) := by
    intro i x _
    refine ⟨p^(N-k i) • (p^d • x),⟨Submodule.mem_top,H.nsmul_mem (hd x) _⟩,?_⟩
    change p^(k i) • (p^(N-k i) • (p^d • x)) = _
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le (show k i ≤ N from Nat.sub_le _ _),
      pow_add,mul_smul]
  obtain ⟨K,_,c,h⟩ := sweep hp j E k (le_top (a:=H)) hR hB N
  rw [cod_top,sub_zero,sub_zero] at c
  refine ⟨K,c,?_⟩
  intro t ht x hx
  have y := h (N-t) (Nat.sub_le _ _) x Submodule.mem_top
    (fun i hi => ⟨Submodule.mem_top,depth_incr K
      (show t ≤ k i by unfold k;omega) (show x ∈ depth p t K from hx)⟩)
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp y
  have he : k (N-t) = t := by unfold k;omega
  have hz : p^t • b = 0 := by rw [←he];exact hb.2
  exact ⟨a,ha,by rw [←e,smul_add,hz,add_zero]⟩

lemma trim_high (hp : p.Prime) (A : Submodule ℤ X) (j N d : ℕ) :
    ∃ K : Submodule ℤ X,
      ((j:ℝ)+1) * cod p K ≤ (N+d : ℕ) * ((d:ℝ) * dropP p A) ∧
      ∀ t ≤ N, ∀ x : X, p^t • x ∈ K →
        ∃ y ∈ A ⊔ LinearMap.range (scale p d), p^t • (p^j • x) = p^t • y := by
  let H := A ⊔ LinearMap.range (scale p d)
  have hd : ∀ x : X, p^d • x ∈ H :=
    fun x => Submodule.mem_sup_right ⟨x,rfl⟩
  obtain ⟨K,c,h⟩ := reverse_sweep hp H hd N j
  have z : cod p H ≤ d * dropP p A := by
    unfold H;rw [truncation];exact (scales A d).2
  exact ⟨K,c.trans (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)),h⟩

end
end TwinFiltration
