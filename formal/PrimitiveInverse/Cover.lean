import PrimitiveInverse.Mass
import PrimitiveInverse.Escape

/-! One polynomial out of the ideal removes a definite fraction of
any finite-coordinate cover of the common zero event. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

namespace Frame
variable (B : Frame u p n t)

variable (K : ∀ r, Data p (n r) → Prop)

structure Cover where
  f : B.Point → ℝ
  cyl : B.Cyl f
  pos : ∀ y, 0 ≤ f y
  full : ∀ᶠ r in u, ∀ x, K r x → f (B.sample r x) = 1

def Separates : Prop :=
  ∀ D : Finset B.Idx, ∃ f ∈ forms p n t, f ∉ B.ideal D t ∧
    ∀ᶠ r in u, ∀ x, K r x → f r x = 0

variable {B K} [Fintype κ] [Fact p.Prime]

lemma cover_step (d : Decay u p n t) (ht : t.Nonempty) (sep : B.Separates K)
    (C : B.Cover K) :
    ∃ C' : B.Cover K, B.mass C'.f ≤ B.mass C.f * (1-(Fintype.card (Finset κ):ℝ)⁻¹) := by
  obtain ⟨D,hD⟩ := C.cyl
  obtain ⟨f,hf,hn,hk⟩ := sep D
  obtain ⟨P,⟨E,hE⟩,hP,he,v,hv,hv'⟩ := escape ht hf hn
  let R := fun y => if P y = 0 then 0 else C.f y
  have hc : B.Cyl R := by
    refine ⟨D ∪ E,?_⟩
    intro x y h
    simp only [R,hD x y (fun j hj => h j (Finset.mem_union_left _ hj)),
      hE x y (fun j hj => h j (Finset.mem_union_right _ hj))]
  have hcov : ∀ y, C.f y ≤ ∑ S : Finset κ, R (y+B.erase S v) := by
    intro y
    obtain ⟨S,hS⟩ := hP.detect hv' y
    have h₁ : R (y+B.erase S v) = C.f y := by
      unfold R;rw [if_neg hS]
      apply hD
      intro j hj
      simp [erase,hv j hj]
    rw [←h₁]
    exact Finset.single_le_sum (f:=fun S => R (y+B.erase S v))
      (fun _ _ => by dsimp only [R];split;exact le_rfl;exact C.pos _) (Finset.mem_univ _)
  have hl : B.mass C.f ≤ Fintype.card (Finset κ) * B.mass R := by
    have hu := tendsto_finset_sum (Finset.univ : Finset (Finset κ))
      (fun S _ => mass_shift d hc (B.erase S v))
    have h := le_of_tendsto_of_tendsto' (mass_limit d C.cyl) hu (fun r => by
      rw [←Finset.expect_sum_comm]
      exact Finset.expect_le_expect (fun x _ => hcov (B.sample r x)))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h
  have hc' : B.Cyl (C.f-R) := by
    obtain ⟨L,hL⟩ := hc
    refine ⟨D ∪ L,?_⟩
    intro x y h
    rw [Pi.sub_apply,Pi.sub_apply,hD x y (fun j hj => h j (Finset.mem_union_left _ hj)),
      hL x y (fun j hj => h j (Finset.mem_union_right _ hj))]
  have hp : ∀ y, 0 ≤ (C.f-R) y := by
    intro y;rw [Pi.sub_apply];unfold R;split <;> simp [C.pos]
  have ht' : ∀ᶠ r in u, ∀ x, K r x → (C.f-R) (B.sample r x) = 1 := by
    filter_upwards [C.full,hk,he] with r h₁ h₂ h₃ x hx
    simp only [Pi.sub_apply,R,←h₃ x,h₂ x hx,if_true,sub_zero,h₁ x hx]
  refine ⟨⟨C.f-R,hc',hp,ht'⟩,?_⟩
  have hsub : B.mass (C.f-R) = B.mass C.f - B.mass R := by
    apply tendsto_nhds_unique (mass_limit d hc')
    refine ((mass_limit d C.cyl).sub (mass_limit d hc)).congr' (Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply,freq,Finset.expect_sub_distrib]
  change B.mass (C.f-R) ≤ _
  rw [hsub,mul_sub,mul_one,sub_le_sub_iff_left,←div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])

end Frame

end
end PrimitiveInverse
