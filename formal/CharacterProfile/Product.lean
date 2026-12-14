import CharacterProfile.Palette
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Multiplicative upper envelope via the price theorem. -/
noncomputable section
namespace CharacterProfile
open MatchTPP PriceDigits
open scoped Classical
variable {J κ I W : Type*} [Fintype J] [AddCommGroup W]
  {p : ℕ} [Fact p.Prime] {n : ℕ} {g : J → W}

theorem small (ann : ∀ j, (p^n) • g j = 0)
    {a : J → ℕ} (h : Survives p g a) (i : J) : a i < p^n := by
  letI : CharP (Alg p W) p := MatchTPP.charP
  let δ := AddMonoidAlgebra.of (ZMod p) W
  by_contra! large
  apply h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  obtain ⟨z,eq⟩ := replace_eq p δ (g i) n
  have zero : inc δ (g i) ^ (p^n) = 0 := by
    rw [ann,CharP.cast_eq_zero _ p,zero_mul,zero_mul,add_zero] at eq
    exact eq.symm.trans (by simp [inc])
  exact pow_eq_zero_of_le large zero

omit [Fact p.Prime] in
lemma log_price {v : J → ℕ} (ok : ∀ j, 1 < v j) (a : J → ℕ) :
    Real.log (∏ j, (v j : ℝ) ^ a j) = cost (fun j => Real.log (v j)) a := by
  have nz (i : J) : 0 < (v i : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one (ok i)
  rw [Real.log_prod (fun i _ => (pow_pos (nz i) _).ne')]
  simp only [Real.log_pow,cost,nsmul_eq_mul]

variable [Fintype I] [Fintype κ]

theorem product_bound (hn : 0 < n) (ann : ∀ j, (p^n) • g j = 0)
    (A : J → Finset κ) {r : I → κ → ℕ} {c : I → κ → W}
    (ok : ∀ i t, ∃ j, t ∈ A j ∧ c i t = g j)
    (h : Matching (dotN κ W) r c) :
    ∃ m, zeroFree g m ∧ Fintype.card I ≤
      (p^n)^Fintype.card J * ∏ j, ((A j).card + p^n)^m j := by
  letI : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J)
        (Fintype.equivFin J).injective
  let v (j : J) := (A j).card + p^n
  have big (j : J) : 1 < v j :=
    lt_of_lt_of_le (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne') (Nat.le_add_left _ _)
  have pv (j : J) : 0 < (v j : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one (big j)
  let w (j : J) := Real.log (v j)
  have pos (j : J) : 0 < w j := Real.log_pos (by exact_mod_cast big j)
  let m := greedy p n g w
  refine ⟨m,(box pos ann).free,?_⟩
  let P := (Finset.univ.image (fun x : J → Fin (p^n) => fun j => (x j).val)).filter
    (fun a => Survives p g a)
  have cp : P.card ≤ (p^n)^Fintype.card J := by
    refine Finset.card_filter_le _ _ |>.trans (Finset.card_image_le.trans ?_)
    simp
  have incP (a : J → ℕ) (ha : Survives p g a) : a ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨fun j => ⟨a j,small ann ha j⟩,Finset.mem_univ _,rfl⟩,ha⟩
  have lhs := palette p A g P incP ok h
  refine lhs.trans (le_trans ?_ (Nat.mul_le_mul_right (∏ j, v j ^ m j) cp))
  rw [← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  have sa : Survives p g a := (Finset.mem_filter.mp ha).2
  refine le_trans (b:= ∏ j, v j ^ a j) (Finset.prod_le_prod' ?_) ?_
  · intro j _
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
    unfold v
    have := small ann sa j
    omega
  haveI : CharP (Alg p W) p := MatchTPP.charP
  have eq := upper (AddMonoidAlgebra.of (ZMod p) W) pos hn ann a sa
  have le : ∏ j, (v j : ℝ) ^ a j ≤ ∏ j, (v j : ℝ) ^ m j := by
    rw [← Real.log_le_log_iff (Finset.prod_pos fun i _ => pow_pos (pv i) _)
        (Finset.prod_pos fun i _ => pow_pos (pv i) _),log_price big,log_price big]
    exact eq
  exact_mod_cast le

end CharacterProfile
