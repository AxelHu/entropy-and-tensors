import PolynomialSpectrum.Moves

/-! Keeping all protected means while lifting a low-degree pattern. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {A : Type} [AddCommGroup A] {P : ∀ n, X n × Y n → A}
  {U V : Type} [AddCommGroup U] [AddCommGroup V]
  {B : Type} [AddCommGroup B] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V] [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]

def Fits (u : Ultrafilter ℕ) (P : ∀ n, X n × Y n → A) (R : U × V → A)
    (χ : AddChar A ℂ) :=
  Tendsto (fun n => law (P n) χ) u (𝓝 (law R χ))

def ModelAt (u : Ultrafilter ℕ) (P : ∀ n, X n × Y n → A) :=
  ∃ (U V : Alphabet) (R : U.obj × V.obj → A), Present u P R ∧ ∀ χ, Fits u P R χ

omit [Fintype A] [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
    [AddCommGroup U] [AddCommGroup V] in
lemma Fits.transfer {Q : ∀ n, X n × Y n → B} {S : U × V → B}
    (h : ∀ χ, Fits u Q S χ) (θ : B → A) (χ : AddChar A ℂ) :
    Fits u (fun n x => θ (Q n x)) (fun x => θ (S x)) χ := by
  have ht : Tendsto (fun n => law (Q n)) u (𝓝 (law S)) := tendsto_pi_nhds.mpr h
  have hf := ((continuous_apply χ).comp (transport_continuous θ)).tendsto (law S)
  simpa only [Fits,Function.comp_def,transport_law] using hf.comp ht

omit [Fintype A] [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
    [AddCommGroup U] [AddCommGroup V] in
lemma Fits.replace {R T : U × V → A} {Q : ∀ n, X n × Y n → A}
    {χ : AddChar A ℂ} (h : Fits u Q T χ)
    (h₀ : ∀ᶠ n in u, ∀ z, χ (P n z - Q n z) = 1)
    (h₁ : ∀ z, χ (R z - T z) = 1) : Fits u P R χ := by
  have eq (x y : A) (h : χ (x-y) = 1) : χ x = χ y := by
    rw [←sub_add_cancel x y,χ.map_add_eq_mul,h,one_mul]
  have hR : law R χ = law T χ := Finset.expect_congr rfl fun z _ => eq _ _ (h₁ z)
  rw [Fits,hR]
  apply Tendsto.congr' _ h
  filter_upwards [h₀] with n hn
  exact Finset.expect_congr rfl fun z _ => (eq _ _ (hn z)).symm

omit [Fintype B] [Fintype U] [Fintype V] [AddCommGroup B] [∀ n, Fintype (X n)]
    [∀ n, Fintype (Y n)] in
lemma choose_row {Q : ∀ n, X n × Y n → B} {S : U × V → B} (h : Present u Q S) :
    ∃ s : ∀ n, Row U V (X n) (Y n), ∀ᶠ n in u, tab (Q n) (s n) = S := by
  let s (n : ℕ) := if hn : Occurs (Q n) S then hn.choose else 0
  refine ⟨s,?_⟩
  unfold Present at h
  filter_upwards [h] with n hn
  rw [show s n = hn.choose by simp [s,hn]]
  exact hn.choose_spec

lemma lift_rows (P : ∀ n, X n × Y n → A) {Q : ∀ n, X n × Y n → B} {S : U × V → B}
    (h : Present u Q S) (hf : ∀ χ, Fits u Q S χ)
    {H : AddSubgroup A} {θ : B → A} (he : ∀ᶠ n in u, ∀ z, P n z - θ (Q n z) ∈ H) :
    ∃ R : U × V → A, Present u P R ∧
      ∀ χ : AddChar A ℂ, H ≤ charKernel χ → Fits u P R χ := by
  obtain ⟨s,hs⟩ := choose_row h
  obtain ⟨R,hr⟩ := fixed u (fun n => tab (P n) (s n))
  refine ⟨R,?_,?_⟩
  · unfold Present
    filter_upwards [hr] with n hn
    exact ⟨s n,hn⟩
  intro χ hχ
  apply (Fits.transfer hf θ χ).replace
  · filter_upwards [he] with n hn z
    exact hχ (hn z)
  obtain ⟨n,hn,hq,hp⟩ := (he.and (hs.and hr)).exists
  intro z
  rw [←hp,←hq]
  exact hχ (hn (view z (s n)))

end PolynomialSpectrum
