import PolynomialSpectrum.Moves

/-! Differencing a permitted power pattern until its character is balanced. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {T A : Type} [AddCommGroup T] [AddCommGroup A] [Fintype T]
  {d : ℕ} {χ : AddChar A ℂ} {f : T → A}

lemma variation (hv : ∃ x y, χ (f x) ≠ χ (f y)) (hb : law f χ ≠ 0) :
    ∃ t x y, χ (diff f t x) ≠ χ (diff f t y) := by
  by_contra! he
  obtain ⟨x,y,hxy⟩ := hv
  let t := x-y
  let r := χ (diff f t y)
  have hr (a : T) : χ (f (a+t)) = r * χ (f a) := by
    rw [show r = χ (diff f t a) from he t y a,←χ.map_add_eq_mul,diff,sub_add_cancel]
  have hm : law f χ = r * law f χ := by
    rw [law,mean,Finset.mul_expect]
    exact (Fintype.expect_equiv (Equiv.addRight t) _ _ (fun a => (hr a).symm)).symm
  have h₀ := hr y
  rw [show y+t = x by unfold t;abel] at h₀
  have ha : r = 1 := mul_right_cancel₀ hb (hm.symm.trans (one_mul _).symm)
  rw [ha,one_mul] at h₀
  exact hxy h₀

lemma balance {D : (T → A) → Prop} (hd : ∀ f, D f → ∀ t, D (diff f t))
    (hp : Poly d f) (hD : D f) (hv : ∃ x y, χ (f x) ≠ χ (f y)) :
    ∃ g, D g ∧ law g χ = 0 := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,y,hxy⟩ := hv
    rw [Poly] at hp
    exact (hxy (congrArg χ (hp x y))).elim
  | succ d ih =>
    by_cases hb : law f χ = 0
    · exact ⟨f,hD,hb⟩
    obtain ⟨t,h⟩ := variation hv hb
    exact ih (poly_succ.mp hp t) (hd f hD t) h


variable {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {P : ∀ n, X n × Y n → A}
  {U V : Type} [AddCommGroup U] [AddCommGroup V]

lemma on_axis {T : Type} [AddCommGroup T] {H : AddSubgroup A}
    {g : T → A} (hg : ∀ t, g t ∈ H)
    (hm : (fun z : (U × T) × V => g z.1.2) ∈ moves d u P (U × T) V) (a : T) :
    (∀ t, diff g a t ∈ H) ∧
      (fun z : (U × T) × V => diff g a z.1.2) ∈ moves d u P (U × T) V := by
  refine ⟨fun t => H.sub_mem (hg _) (hg _),?_⟩
  exact (moves d u P (U × T) V).sub_mem (turn_mem hm (0,a)) hm

end PolynomialSpectrum
