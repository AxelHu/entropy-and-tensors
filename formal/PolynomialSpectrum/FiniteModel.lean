import PolynomialSpectrum.Completion

/-! Finite marked models of limiting laws on bounded-exponent inputs. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {A : Type} [AddCommGroup A] {P : ∀ n, X n × Y n → A}
  [Fintype A] [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]

lemma model_const (hp : ∀ n, Split 0 (P n)) (u : Ultrafilter ℕ) : ModelAt u P := by
  obtain ⟨a,ha⟩ := fixed u (fun n => P n 0)
  let S : Alphabet := {obj:=ZMod 1}
  have he : ∀ᶠ n in u, ∀ z, P n z = a := by
    filter_upwards [ha] with n hn z
    have h := (hp n).poly
    rw [Poly] at h
    exact (h _ 0).trans hn
  refine ⟨S,S,fun _ => a,?_,?_⟩
  · unfold Present
    filter_upwards [he] with n hn
    exact ⟨0,funext fun _ => hn _⟩
  intro χ
  unfold Fits
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  simp [law,mean,hn]

theorem finite_model {M : ℕ} [NeZero M]
    (ax : ∀ n, ∀ x : X n, M • x = 0) (ay : ∀ n, ∀ y : Y n, M • y = 0)
    (hp : ∀ n, Split d (P n)) (u : Ultrafilter ℕ) : ModelAt u P := by
  induction d generalizing A with
  | zero => exact model_const hp u
  | succ d ih =>
    obtain ⟨B,Q,θ,hq,he⟩ := silent_bundle d u P
    obtain ⟨U,V,S,hs,hf⟩ := ih hq
    obtain ⟨R,hr,hR⟩ := lift_rows P hs hf he
    let N := Fintype.card A * M
    haveI : NeZero N := ⟨mul_ne_zero Fintype.card_ne_zero (NeZero.ne M)⟩
    have hx (n : ℕ) (x : X n) : N • x = 0 := by
      unfold N
      rw [mul_smul,ax,smul_zero]
    have hy (n : ℕ) (y : Y n) : N • y = 0 := by
      unfold N
      rw [mul_smul,ay,smul_zero]
    have ha (a : A) : N • a = 0 := by
      unfold N
      rw [mul_comm,mul_smul,card_nsmul_eq_zero,smul_zero]
    exact hr.finish hp hx hy ha hR

theorem marked_attainment {M : ℕ} [NeZero M]
    (ax : ∀ n, ∀ x : X n, M • x = 0) (ay : ∀ n, ∀ y : Y n, M • y = 0)
    (hp : ∀ n, Split d (P n)) {μ : Law A}
    (hm : Tendsto (fun n => law (P n)) u (𝓝 μ)) :
    ∃ (U V : Alphabet) (R : U.obj × V.obj → A),
      Present u P R ∧ Split d R ∧ law R = μ := by
  obtain ⟨U,V,R,hr,hχ⟩ := finite_model ax ay hp u
  obtain ⟨n,hn⟩ := hr.exists
  refine ⟨U,V,R,hr,hn.split (hp n),?_⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.mpr hχ) hm

#print axioms marked_attainment

end PolynomialSpectrum
