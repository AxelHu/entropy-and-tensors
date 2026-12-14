import PolynomialSpectrum.Cube
import PolynomialSpectrum.Coarse

/-! One short correction step converts small average error to uniform accuracy. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {N : ℕ} [NeZero N] {X Y : Type} [AddCommGroup X] [Fintype X]
  [AddCommGroup Y] [Fintype Y] {I : Type} [Fintype I]

lemma correct (dec : (I → ZMod N) → ZMod N) (L : I → (X × Y →+ X))
    (hL : ∀ (i : I) (x : X) (v : X → ℝ), (𝔼 y, v (L i (x,y))) = 𝔼 z, v z)
    {f g : X → ZMod N} (he : ∀ x y, dec (fun i => f (L i (x,y))) = f x)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hg : (𝔼 x, if f x = g x then (0 : ℝ) else 1) ≤ ρ / (8 * (Fintype.card I + 1))) :
    ∀ x, ‖ZMod.stdAddChar (f x) -
      𝔼 y, ZMod.stdAddChar (dec (fun i => g (L i (x,y))))‖ ≤ ρ / 4 := by
  intro x
  let e (z : X) := if f z = g z then (0:ℝ) else 1
  let b (y : Y) := dec (fun i => g (L i (x,y)))
  have hn (z : X) : 0 ≤ e z := by unfold e;split <;> simp
  have h (y : Y) : ‖ZMod.stdAddChar (f x) - ZMod.stdAddChar (b y)‖ ≤
      2 * ∑ i, e (L i (x,y)) := by
    by_cases ht : ∀ i, f (L i (x,y)) = g (L i (x,y))
    · have hd : f x = b y := (he x y).symm.trans (congrArg dec (funext ht))
      rw [hd,sub_self,norm_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => hn _)
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    have hu := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => e (L j (x,y)))
      (fun _ _ => hn _) (Finset.mem_univ i)
    dsimp only at hu
    rw [show e (L i (x,y)) = 1 by simp [e,hi]] at hu
    refine (norm_sub_le _ _).trans ?_
    rw [AddChar.norm_apply,AddChar.norm_apply]
    linarith
  rw [← Fintype.expect_const (ι:=Y) (ZMod.stdAddChar (f x)),←Finset.expect_sub_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ((Finset.expect_le_expect
    (fun y _ => h y)).trans ?_)
  rw [←Finset.mul_expect,Finset.expect_sum_comm]
  simp only [hL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h' : (𝔼 z, e z) ≤ ρ / (8 * (Fintype.card I + 1)) := hg
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h'
    (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  linarith

end PolynomialSpectrum
