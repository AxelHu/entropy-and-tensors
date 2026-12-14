import SlidingPencil.Transaction

/-! Select pivots by their summed rank on the diagonal depths. The profile
shrinks geometrically even though the cuts are paid on a different interval. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
  {K V : Submodule ℤ X} {L U : Submodule ℤ Y} {s n k h : ℕ}

lemma window_iter (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    (T : Z →ₗ[ℤ] Pair X Y W) (hk : K ≤ V) (hl : L ≤ U)
    (hv : ∀ z, ∀ x ∈ V, ∀ y ∈ U, p^s • T z x y = 0)
    (hB : 2*(cod p V + cod p U) < 2^h) (hn : s + k*h ≤ n)
    (J : Finset ℕ) (hj : ∀ t ∈ J, s + k*h ≤ t ∧ t ≤ n) (i : ℕ) :
    ∃ K' ≤ K, ∃ L' ≤ L,
      k * (cod p K' + cod p L' - (cod p K + cod p L)) ≤
        i * (2*((s+n:ℕ):ℝ)) * (tally p V U K' L' s - tally p V U K L n) ∧
      ∀ z, (2:ℝ)^i * profile p J K' L' (T z) ≤ J.card*(cod p V + cod p U) := by
  induction i with
  | zero =>
    refine ⟨K,le_rfl,L,le_rfl,by simp,?_⟩
    intro z
    rw [pow_zero,one_mul,profile]
    have h' := box_rank (p:=p) V U (p^s • T z) (hv z)
    rw [ker_smul] at h'
    apply le_trans (b:=∑ _ ∈ J, (cod p V + cod p U))
    · refine Finset.sum_le_sum fun t ht => ?_
      apply le_trans (weight_le_ker _ _ _)
      rw [ker_smul]
      exact (cod_anti (depth_incr (T z).ker (by have := hj t ht; omega : s ≤ t))).trans h'
    · simp [mul_add]
  | succ i ih =>
    obtain ⟨A,ha,B,hb,h₁,h₂⟩ := ih
    obtain ⟨d,_,hd⟩ := Set.Finite.exists_maximalFor
      (fun z => profile p J A B (T z)) Set.univ Set.finite_univ ⟨0,Set.mem_univ _⟩
    have hi (z : Z) : profile p J A B (T z) ≤ profile p J A B (T d) :=
      le_of_not_gt fun h => h.not_ge (hd (Set.mem_univ z) h.le)
    obtain ⟨K',hK,L',hL,hc,hs⟩ := transaction hp hX hY (T d) (ha.trans hk) (hb.trans hl) (hv d)
      hB hn J hj
    refine ⟨K',hK.trans ha,L',hL.trans hb,?_,?_⟩
    · have e₁ := tally_mono (p:=p) (V:=V) (U:=U) hK hL (le_refl s)
      have e₂ := tally_mono (p:=p) (V:=V) (U:=U) ha hb (le_refl n)
      have e₃ := mul_le_mul_of_nonneg_left e₁ (by positivity : 0 ≤ (i:ℝ) * (2*((s+n:ℕ):ℝ)))
      have e₄ := mul_le_mul_of_nonneg_left e₂ (by positivity : 0 ≤ 2*((s+n:ℕ):ℝ))
      simp only [Nat.cast_succ]; linarith
    intro z
    have he := hs (T z)
    rw [← map_add] at he
    have hd' : 2 * profile p J K' L' (T z) ≤ profile p J A B (T d) := by
      linarith [hi z,hi (z+d)]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hd' (by positivity)).trans (h₂ d)

lemma window (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    (T : Z →ₗ[ℤ] Pair X Y W) (hk : K ≤ V) (hl : L ≤ U)
    (hv : ∀ z, ∀ x ∈ V, ∀ y ∈ U, p^s • T z x y = 0)
    (hB : 2*(cod p V + cod p U) < 2^h) (hn : s + k*h ≤ n)
    (J : Finset ℕ) (hj : ∀ t ∈ J, s + k*h ≤ t ∧ t ≤ n)
    (hi : J.card*(cod p V + cod p U) < 2^h) :
    ∃ K' ≤ K, ∃ L' ≤ L,
      k * (cod p K' + cod p L' - (cod p K + cod p L)) ≤
        h * (2*((s+n:ℕ):ℝ)) * (tally p V U K' L' s - tally p V U K L n) ∧
      ∀ t ∈ J, ∀ x ∈ depth p t K', ∀ y ∈ depth p t L', ∀ z, p^t • T z x y = 0 := by
  obtain ⟨K',hK,L',hL,hc,hr⟩ := window_iter hp hX hY T hk hl hv hB hn J hj h
  refine ⟨K',hK,L',hL,hc,?_⟩
  intro t ht x hx y hy z
  have ha : profile p J K' L' (T z) < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^h)
    rw [mul_one]
    exact (hr z).trans_lt hi
  have hb : weight p (depth p t K') (depth p t L') (p^t • T z) < 1 :=
    lt_of_le_of_lt (Finset.single_le_sum
      (f:=fun u => weight p (depth p u K') (depth p u L') (p^u • T z))
      (fun _ _ => weight_nonneg _ _ _) ht) ha
  exact weight_lt_one hp hX hb _ hx _ hy

end
end SlidingPencil
