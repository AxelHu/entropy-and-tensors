import BiasCompression.Fibres
import BiasCompression.Averaging

/-! Compression of any bilinear map of finite modules. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable {X : Type*} [AddCommGroup X] [Module R X]
  (B : X →ₗ[R] M →ₗ[R] N)
variable [Finite X] [Finite M] [Finite N]

lemma column_bound [Fintype M] [Fintype (zeros B)] :
    ∑ z : zeros B, vol (B.flip z.val.2).range ≤ Fintype.card (zeros B) * ar B := by
  letI := Fintype.ofFinite (zeros B.flip)
  have h := row_bound B.flip
  rw [ar_flip, ← Fintype.card_congr (swap B),← Equiv.sum_comp (swap B)] at h
  exact h

lemma select_row [Fintype X] [Fintype M] [∀ x, Fintype (LinearMap.ker (B x))]
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x, Fintype.card (LinearMap.ker (B x)) * a * vol (B x).range +
        b * ∑ y : LinearMap.ker (B x), vol (B.flip y.val).range ≤
      Fintype.card (LinearMap.ker (B x)) * ((a+b) * ar B) := by
  letI := Fintype.ofFinite (zeros B)
  let g (z : zeros B) := a * vol (B z.val.1).range +
    b * vol (B.flip z.val.2).range
  have h : ∑ z : zeros B, g z ≤ ∑ _ : zeros B, (a+b)*ar B := by
    simp only [g,sum_add_distrib, ← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (row_bound B) ha,
              mul_le_mul_of_nonneg_left (column_bound B) hb]
  rw [← Equiv.sum_comp (rows B) g,← Equiv.sum_comp (rows B) (fun _ => (a+b)*ar B),
    Fintype.sum_sigma,Fintype.sum_sigma] at h
  by_contra! n
  apply not_lt_of_ge h
  apply Finset.sum_lt_sum_of_nonempty univ_nonempty
  intro x _
  change ∑ _ : LinearMap.ker (B x), (a+b)*ar B <
    ∑ y : LinearMap.ker (B x), (a*vol (B x).range+b*vol (B.flip y.val).range)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,
    nsmul_eq_mul, ← mul_sum, ← mul_assoc]
  linarith [n x]

theorem compression {q : ℕ} (s : Fin q → R) (hq : 2 ≤ q)
    (sep : ∀ i j, i ≠ j → IsUnit (s i - s j)) :
    ∃ (U : Submodule R X) (V : Submodule R M) (L : Submodule R N),
      (∀ x ∈ U, ∀ y ∈ V, B x y ∈ L) ∧
      ((q:ℝ)-1) * (vol X-vol U + (vol M-vol V) + vol L) ≤ (3*(q:ℝ)-1)*ar B := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite M
  letI (y : M) := Fintype.ofFinite (LinearMap.ker (B.flip y))
  have q2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨y,hy⟩ := select_row B.flip (q-1) (2*q) (by linarith) (by positivity)
  let U := LinearMap.ker (B.flip y)
  obtain ⟨V,L,h,hv⟩ := compress s (B.domRestrict U) sep
  refine ⟨U,V,L,fun x hx => h ⟨x,hx⟩,?_⟩
  have e : vol X = vol U + vol (B.flip y).range := split _
  rw [ar_flip] at hy
  change (Fintype.card U:ℝ) * ((q:ℝ)-1) * vol (B.flip y).range +
    2 * (q:ℝ) * (∑ x : U, vol (B x.val).range) ≤ _ at hy
  simp only [LinearMap.domRestrict_apply] at hv
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card U : ℝ) by positivity)
  rw [e]
  linarith

#print axioms compression

end
end BiasCompression
