import PrimitiveInverse.Cover

/-! A common zero event of positive limiting density forces its
entire family of homogeneous equations into a finite primitive ideal. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

namespace Frame
variable (B : Frame u p n t)

variable {B} [Fintype κ] [Fact p.Prime] {K : ∀ r, Data p (n r) → Prop}

lemma covers (d : Decay u p n t) (ht : t.Nonempty) (sep : B.Separates K) (k : ℕ) :
    ∃ C : B.Cover K, B.mass C.f ≤ (1-(Fintype.card (Finset κ):ℝ)⁻¹)^k := by
  induction k with
  | zero =>
    refine ⟨⟨fun _ => 1,⟨∅,fun _ _ _ => rfl⟩,fun _ => zero_le_one,
      Eventually.of_forall (fun _ _ _ => rfl)⟩,?_⟩
    have h : Tendsto (B.freq (fun _ => 1)) u (𝓝 1) := by
      unfold freq
      simpa only [Fintype.expect_const] using
        (tendsto_const_nhds (x:=(1:ℝ)) (f:=(u : Filter ℕ)))
    rw [pow_zero]
    exact h.limUnder_eq.le
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨C',h'⟩ := cover_step d ht sep C
    refine ⟨C',h'.trans ?_⟩
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right hC
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Finset κ))))

theorem thin (d : Decay u p n t) (ht : t.Nonempty) (sep : B.Separates K) :
    Tendsto (fun r => 𝔼 x, if K r x then (1:ℝ) else 0) u (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    exact Eventually.of_forall (fun _ => hz.trans_le (Finset.expect_nonneg
      (fun _ _ => by split <;> simp)))
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε
    (show 1-(Fintype.card (Finset κ):ℝ)⁻¹ < 1 from sub_lt_self _ (by positivity))
  obtain ⟨C,hC⟩ := covers d ht sep k
  filter_upwards [(mass_limit d C.cyl).eventually_lt_const (hC.trans_lt hk),C.full] with r hr h
  refine lt_of_le_of_lt (Finset.expect_le_expect ?_) hr
  intro x _
  by_cases hx : K r x
  · simp only [if_pos hx,h x hx,le_refl]
  · rw [if_neg hx];exact C.pos _

#print axioms thin

end Frame

end
end PrimitiveInverse
