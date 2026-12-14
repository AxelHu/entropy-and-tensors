import LayerPacking.Profile

/-! Simultaneous compression on an arbitrary finite collection of depths. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


variable [Finite X] [Finite Y] [Finite Z] [Finite W]

lemma iterate_profile (hp : p.Prime) (J : Finset ℕ) {m : ℕ} (hm : ∀ t ∈ J, 2*m ≤ t)
    (F : Z →ₗ[ℤ] Pair X Y W) {b : ℝ}
    (hF : ∀ z, cod p (depth p m (F z).ker) ≤ b ∧ cod p (depth p m (F z).flip.ker) ≤ b)
    (i : ℕ) :
    ∃ (K : Submodule ℤ X) (L : Submodule ℤ Y),
      cod p K + cod p L ≤ i*(4*b) ∧
      ∀ z, (2:ℝ)^i * profile p J K L (F z) ≤ J.card*b := by
  induction i with
  | zero =>
    refine ⟨⊤,⊤, by simp,?_⟩
    intro z
    rw [pow_zero,one_mul,profile]
    apply le_trans (b:=∑ _ ∈ J, b)
    · refine Finset.sum_le_sum fun t ht => ?_
      apply le_trans (weight_le_ker _ _ _)
      rw [ker_smul]
      exact (cod_anti (depth_incr (F z).ker (by have := hm t ht; omega : m ≤ t))).trans (hF z).1
    · simp
  | succ i ih =>
    obtain ⟨K,L,h₁,h₂⟩ := ih
    obtain ⟨d,_,hd⟩ := Set.Finite.exists_maximalFor
      (fun z => profile p J K L (F z)) Set.univ Set.finite_univ ⟨0,Set.mem_univ _⟩
    have hi (z : Z) : profile p J K L (F z) ≤ profile p J K L (F d) :=
      le_of_not_gt fun h => h.not_ge (hd (Set.mem_univ z) h.le)
    obtain ⟨K',L',hc,hs⟩ := profile_step hp J hm K L (F d) (hF d).1 (hF d).2
    refine ⟨K',L',?_,?_⟩
    · push_cast; linarith
    intro z
    have ha := hs (F z)
    rw [← map_add] at ha
    have hb : 2 * profile p J K' L' (F z) ≤ profile p J K L (F d) := by
      linarith [hi z,hi (z+d)]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (h₂ d)

theorem simultaneous (hp : p.Prime) (hX : Primary p X) (J : Finset ℕ)
    {m : ℕ} (hm : ∀ t ∈ J, 2*m ≤ t)
    (F : Z →ₗ[ℤ] Pair X Y W) {b : ℝ}
    (hF : ∀ z, cod p (depth p m (F z).ker) ≤ b ∧ cod p (depth p m (F z).flip.ker) ≤ b)
    {i : ℕ} (hi : J.card*b < (2:ℝ)^i) :
    ∃ (K : Submodule ℤ X) (L : Submodule ℤ Y),
      cod p K + cod p L ≤ i*(4*b) ∧
      ∀ t ∈ J, ∀ x ∈ depth p t K, ∀ y ∈ depth p t L, ∀ z, p^t • F z x y = 0 := by
  obtain ⟨K,L,hc,hr⟩ := iterate_profile hp J hm F hF i
  refine ⟨K,L,hc,?_⟩
  intro t ht x hx y hy z
  have ha : profile p J K L (F z) < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^i)
    rw [mul_one]
    exact (hr z).trans_lt hi
  have hb : weight p (depth p t K) (depth p t L) (p^t • F z) < 1 :=
    lt_of_le_of_lt (Finset.single_le_sum
      (f:=fun u => weight p (depth p u K) (depth p u L) (p^u • F z))
      (fun _ _ => weight_nonneg _ _ _) ht) ha
  exact weight_lt_one hp hX hb _ hx _ hy

#print axioms simultaneous

end
end LayerPacking
