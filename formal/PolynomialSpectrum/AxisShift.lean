import PolynomialSpectrum.MoveTests
import PolynomialSpectrum.AxisBalance

/-! An extra independent finite axis can cancel any unprotected character. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {A : Type} [AddCommGroup A] {P : ∀ n, X n × Y n → A}
  {U V : Type} [AddCommGroup U] [AddCommGroup V] {M : ℕ} [NeZero M]
  [Fintype U] [Fintype V] [Fintype A]
  [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
  {R : U × V → A} {χ : AddChar A ℂ} {a : A}

omit [Fintype A] [Fintype U] [Fintype V] [∀ n, Fintype (X n)]
    [∀ n, Fintype (Y n)] [AddCommGroup A] in
lemma Present.extendX {T : Type} [AddCommGroup T] (h : Present u P R) :
    Present u P (fun z : (U × T) × V => R (z.1.1,z.2)) := by
  unfold Present at *
  filter_upwards [h] with n hn
  convert hn.pre 0 (AddMonoidHom.fst U T) (AddMonoidHom.id V) using 1
  funext z
  change R (z.1.1,z.2) = R (0+z.1.1,z.2)
  rw [zero_add]

omit [Fintype A] [Fintype U] [Fintype V] [∀ n, Fintype (X n)]
    [∀ n, Fintype (Y n)] [AddCommGroup A] in
lemma Present.extendY {T : Type} [AddCommGroup T] (h : Present u P R) :
    Present u P (fun z : U × V × T => R (z.1,z.2.1)) := by
  unfold Present at *
  filter_upwards [h] with n hn
  convert hn.pre 0 (AddMonoidHom.id U) (AddMonoidHom.fst V T) using 1
  funext z
  change R (z.1,z.2.1) = R (0+z.1,z.2.1)
  rw [zero_add]

lemma Present.horiz (h : Present u P R) (hp : ∀ n, Split (d+1) (P n))
    (ax : ∀ n, ∀ x : X n, M • x = 0) (aa : ∀ a : A, M • a = 0)
    (ha : a ∈ horizontal d u P) (hc : χ a ≠ 1) :
    ∃ g : ZMod M → A, (∀ t, g t ∈ silent d u P) ∧ law g χ = 0 ∧
      Present u P (fun z : (U × ZMod M) × V => R (z.1.1,z.2) + g z.1.2) := by
  let D (g : ZMod M → A) := (∀ t, g t ∈ horizontal d u P) ∧
    (fun z : (U × ZMod M) × V => g z.1.2) ∈ moves d u P (U × ZMod M) V
  let f (t : ZMod M) := t.val^(d+1) • a
  have hD : D f := ⟨fun _ => (horizontal d u P).nsmul_mem ha _,
    horizontal_move hp (AddMonoidHom.snd U (ZMod M)) ax ha⟩
  have hv : ∃ x y, χ (f x) ≠ χ (f y) := by
    refine ⟨1,0,?_⟩
    simp only [f,←axis_power aa,one_pow,zero_pow (Nat.succ_ne_zero _),map_zero,
      AddChar.map_zero_eq_one]
    rwa [show axis aa a 1 = a by simpa using axis_cast aa a 1]
  obtain ⟨g,⟨hg,hm⟩,hz⟩ := balance (D:=D) (fun _ h t => on_axis h.1 h.2 t)
    (power_direction _ _ aa a) hD hv
  exact ⟨g,fun t => (show horizontal d u P ≤ silent d u P from le_sup_left) (hg t),
    hz,h.extendX.move hp hm⟩

lemma Present.verti (h : Present u P R) (hp : ∀ n, Split (d+1) (P n))
    (ay : ∀ n, ∀ y : Y n, M • y = 0) (aa : ∀ a : A, M • a = 0)
    (ha : a ∈ vertical d u P) (hc : χ a ≠ 1) :
    ∃ g : ZMod M → A, (∀ t, g t ∈ silent d u P) ∧ law g χ = 0 ∧
      Present u P (fun z : U × V × ZMod M => R (z.1,z.2.1) + g z.2.2) := by
  have hn : χ.compAddMonoidHom (axis aa a) ≠ 0 := by
    intro he
    have h₀ : χ (axis aa a 1) = 1 := DFunLike.congr_fun he 1
    rw [show axis aa a 1 = a by simpa using axis_cast aa a 1] at h₀
    exact hc h₀
  refine ⟨axis aa a,fun t => ?_,AddChar.expect_eq_zero_iff_ne_zero.mpr hn,?_⟩
  · rw [axis_apply]
    exact (show vertical d u P ≤ silent d u P from le_sup_right)
      ((vertical d u P).nsmul_mem ha _)
  simp only [axis_apply]
  exact h.extendY.move hp (vertical_move hp (AddMonoidHom.snd V (ZMod M)) ay ha)

end PolynomialSpectrum
