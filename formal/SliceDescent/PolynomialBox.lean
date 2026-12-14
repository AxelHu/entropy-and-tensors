import SliceDescent.Delta

/-! A small simultaneous zero box for every scaled zero-sum array. -/
namespace SliceDescent.Prime
open Finset ZeroSums Module
noncomputable section

def low (p r d : ℕ) := (Fintype.piFinset fun _ : Fin r => range p).filter
  fun a => d * ∑ i, a i ≤ r * (p-1)

variable {p r d : ℕ}

lemma short (t : Fin r → Choice p d) [NeZero d] (hp : 0 < p) :
    ∃ j, power t j ∈ low p r d := by
  have b : ∑ j, ∑ i, power t j i ≤ r * (p-1) := by
    rw [sum_comm]
    simpa using sum_le_sum (s:=univ) (fun i _ => mult_bound (t i))
  have e : ∃ j, d * ∑ i, power t j i ≤ r * (p-1) := by
    by_contra! h
    have g := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin d))
      (f:=fun _ => r * (p-1)) (g:=fun j => d * ∑ i, power t j i) (fun j _ => h j)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at g
    exact g.not_ge (Nat.mul_le_mul_left _ b)
  obtain ⟨j,hj⟩ := e
  refine ⟨j,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hj⟩⟩
  intro i
  have u := (single_le_sum (s:=univ) (f:=mult (t i)) (fun _ _ => Nat.zero_le _)
    (mem_univ j)).trans (mult_bound (t i))
  exact mem_range.mpr (lt_of_le_of_lt u (by omega))

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Fact p.Prime] [CharP L p]

def test (w : Digits p r → L) (k : Fin r → ℕ) : (Digits p r → L) →ₗ[L] L where
  toFun x := ∑ a, ZMod.castHom (dvd_refl p) L (term k a) * w a * x a
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_left_comm]

variable {w : Digits p r → L}
    {T : (Fin (d+1) → Digits p r) → K}

lemma expansion (pt : Pattern w T) (x : Fin (d+1) → Digits p r → L) :
    extend L T x =
      ∑ t : Fin r → Choice p (d+1),
        ZMod.castHom (dvd_refl p) L (∏ i, sign (t i)) *
        ∏ j, test w (power t j) (x j) := by
  let ι := ZMod.castHom (dvd_refl p) L
  have tr (u : Fin (d+1) → Digits p r) :
      algebraMap K L (T u) =
       ι (∑ t : Fin r → Choice p (d+1), (∏ i, sign (t i)) * ∏ j, term (power t j) (u j)) *
         ∏ j, w (u j) := by
    rw [pt,← expand_zero]; split <;> simp
  unfold extend
  simp_rw [Algebra.smul_def,tr,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  change _ = ι (∏ i, sign (t i)) *
    ∏ j, ∑ a, ι (term (power t j) a) * w a * x j a
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [prod_mul_distrib,map_mul,map_prod,mul_assoc]

theorem drop (pt : Pattern w T) :
    sr L (extend L T) ≤ (d+1) * (low p r (d+1)).card := by
  let f : (Digits p r → L) →ₗ[L] (low p r (d+1) → L) :=
    LinearMap.pi fun a => test w a.val
  let B := fun _ : Fin (d+1) => LinearMap.ker f
  have hv : Vanish (extend L T) B := by
    intro x hx
    rw [expansion pt]
    apply sum_eq_zero
    intro t _
    obtain ⟨i,hi⟩ := short t (Fact.out : p.Prime).pos
    have he : f (x i) = 0 := hx i
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (congrFun he ⟨_,hi⟩))
  apply (sr_le hv).trans
  simp only [bill,B,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (by simpa [finrank_pi] using ker_cost f)

end
end SliceDescent.Prime
