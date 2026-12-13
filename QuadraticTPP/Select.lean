import QuadraticTPP.Fourier
import QuadraticTPP.Square
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.PGroup

/-! The p-primary Gaussian selection principle. -/
namespace QuadraticTPP
variable {p : ℕ} [hp : Fact p.Prime] {V W : Type*} [Group V] [CommGroup W]
    [Fintype V] [Finite W]

theorem select (hv : IsPGroup p V) (hw : IsPGroup p W)
    (q : V → W) (ha : ∀ v, q v = 1 ↔ v = 1)
    (hq : ∀ χ : W →* ℂ, quadratic (χ ∘ q)) :
    ∃ χ : W →* ℂ, (∑ v, χ (q v)) ≠ 0 ∧
      Nat.card V * Nat.card (rad (χ ∘ q)) ≤ Nat.card W ^ 2 := by
  classical
  letI := Fintype.ofFinite (Additive W)
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp hw
  let f (ψ : AddChar (Additive W) ℂ) : W →* ℂ :=
    { toFun := fun x => ψ (Additive.ofMul x)
      map_one' := ψ.map_zero_eq_one
      map_mul' := fun x y => ψ.map_add_eq_mul _ _ }
  have htot : ∑ ψ, ∑ v, f ψ (q v) = (↑(p^s : ℕ) : ℂ) := by
    rw [Finset.sum_comm]
    have he x : Additive.ofMul (q x) = 0 ↔ x = 1 := ha x
    have hc : Fintype.card (Additive W) = p^s := by
      rw [← Nat.card_eq_fintype_card]
      exact hs
    change ∑ v, ∑ ψ : AddChar (Additive W) ℂ, ψ (Additive.ofMul (q v)) = _
    simp only [AddChar.sum_apply_eq_ite, he, hc]
    simp
  have hr ψ v : f ψ (q v) ^ (p^(s+1)) = 1 := by
    rw [pow_succ, pow_mul, ← hs, ← map_pow, pow_card_eq_one', map_one, one_pow]
  obtain ⟨ψ, hn⟩ := Fourier (fun ψ v => f ψ (q v)) hr htot
  let g := f ψ ∘ q
  have hg : (∑ v, g v) ≠ 0 := by
    intro e
    apply hn
    exact ⟨0, by simp [show (∑ v, f ψ (q v)) = 0 from e]⟩
  refine ⟨f ψ, hg, ?_⟩
  by_contra! he
  have hnz v : g v ≠ 0 := (isUnit_iff_ne_zero.mp ((Group.isUnit _).map (f ψ)))
  apply hn
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hv
  obtain ⟨r, hrad⟩ := IsPGroup.iff_card.mp (hv.to_subgroup (rad g))
  change Nat.card W ^ 2 < Nat.card V * Nat.card (rad g) at he
  rw [hs, hn, hrad, ← pow_mul, ← pow_add] at he
  have hle := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp he
  obtain ⟨c, hc⟩ := pow_dvd_pow p (show s*2+1 ≤ n+r from hle)
  rw [pow_succ, pow_mul] at hc
  refine ⟨c, ?_⟩
  change (∑ x, g x) * (∑ y, (g y)⁻¹) = _
  rw [square g hnz (hq _) hg, hn, hrad, ← Nat.cast_mul, ← pow_add, hc]
  push_cast
  rfl

end QuadraticTPP
