import TwinFiltration.Sweep

/-! Ascending heights, with a fixed test exponent and a shrinking
active image. A bounded correction is made inside a prescribed group. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable [Finite X] {A U H J R : Submodule ℤ X}

lemma launch (hp : p.Prime) {k : ℕ} (hu : U ≤ A) (ha : A ≤ R)
    (hr : R ≤ depth p k U) (ht : depth p k ⊥ ≤ R) :
    ∃ K ≤ U, depth p k K ≤ R ∧
      cod p K - cod p U ≤ (k:ℝ)*dropP p A := by
  have f : ∀ x ∈ U, p^k • x ∈ (⊤ ⊓ R : Submodule ℤ X).map (scale p k) :=
    fun x hx => ⟨x,⟨Submodule.mem_top,ha (hu hx)⟩,rfl⟩
  obtain ⟨K,hk,e,c⟩ := trap hp (le_top (a:=R)) hr (inf_le_right.trans ht) f
  simp only [top_inf_eq] at e
  exact ⟨K,hk,e,c.trans (mul_le_mul_of_nonneg_left
    ((soc_bound _ _).trans (drop_anti ha)) (Nat.cast_nonneg _))⟩

lemma forward_sweep (hp : p.Prime) {k : ℕ}
    (hu : U ≤ J) (hh : U ≤ H) (hj : J ≤ R) (hr : R ≤ depth p k U)
    (N j : ℕ) :
    ∃ K ≤ U, ((j:ℝ)+1) * (cod p K - cod p U) ≤ (N+k : ℕ) * (cod p J - cod p R) ∧
      ∀ t ≤ N, k ≤ t → ∀ x ∈ H, p^t • x ∈ K → p^(t-k) • x ∈ R →
        ∃ y ∈ H, p^t • (p^j • x) = p^t • y ∧ p^(t-k) • y ∈ J := by
  let E := fun i : ℕ => H.map (scale p (min i N))
  have hR : ∀ _i : ℕ, R ≤ depth p k U := fun _ => hr
  have hB : ∀ i, ∀ x ∈ U,
      p^(N+k) • x ∈ (E i ⊓ J : Submodule ℤ X).map (scale p k) := by
    intro i x hx
    refine ⟨p^N • x,⟨?_,J.nsmul_mem (hu hx) _⟩,?_⟩
    · refine ⟨p^(N-min i N) • x,H.nsmul_mem (hh hx) _,?_⟩
      change p^(min i N) • (p^(N-min i N) • x) = _
      rw [←mul_smul,←pow_add,Nat.add_sub_of_le (min_le_right i N)]
    change p^k • (p^N • x) = _
    rw [add_comm,pow_add,mul_smul]
  obtain ⟨K,hk,c,h⟩ := sweep hp j E (fun _ => k) hj hR hB N
  refine ⟨K,hk,c,?_⟩
  intro t ht hkt x hx xt xr
  have a : p^k • (p^(t-k) • x) ∈ K := by
    rwa [←mul_smul,←pow_add,Nat.add_sub_of_le hkt]
  have e : ∀ i ≤ t-k, p^(t-k) • x ∈ E i ⊓ depth p k K := by
    intro i hi
    refine ⟨⟨p^(t-k-min i N) • x,H.nsmul_mem hx _,?_⟩,a⟩
    change p^(min i N) • (p^(t-k-min i N) • x) = _
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le ((min_le_left i N).trans hi)]
  have ne : t-k ≤ N := by omega
  obtain ⟨b,hb,_,⟨⟨z,hz,rfl⟩,hb'⟩,eq⟩ := Submodule.mem_sup.mp (h (t-k) ne _ xr e)
  have f : scale p (min (t-k) N) z = p^(t-k) • z := by rw [min_eq_left ne];rfl
  have zz : p^t • z = 0 := by
    have h₀ : p^k • (scale p (min (t-k) N) z) = 0 := hb'
    rwa [f,←mul_smul,←pow_add,Nat.add_sub_of_le hkt] at h₀
  refine ⟨p^j • x-z,H.sub_mem (H.nsmul_mem hx _) hz,by rw [smul_sub,zz,sub_zero],?_⟩
  rw [f,smul_comm (p^j)] at eq
  rwa [smul_sub,←eq,add_sub_cancel_right]

end
end TwinFiltration
