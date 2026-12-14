import PolynomialSpectrum.Rep

/-! Fourier extension of the conditional coding principle. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


def Strong (N d : ℕ) [NeZero N] (u : Ultrafilter ℕ) : Prop :=
  ∀ {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Fintype (X n)]
    (V : ∀ n, X n →+ X n) (P : ∀ n, X n → ZMod N), (∀ n, Good (V n) (d+1) (P n)) →
      ¬ Tendsto (fun n => bias ZMod.stdAddChar (P n)) u (𝓝 0) →
      ∃ (J : Type) (_ : Fintype J) (Q : ∀ n, X n → J → ZMod N)
        (θ : (J → ZMod N) → ZMod N), (∀ n, Good (V n) d (Q n)) ∧
          ∀ᶠ n in u, ∀ x, P n x = θ (Q n x)

def Means (N d : ℕ) [NeZero N] (u : Ultrafilter ℕ) : Prop :=
  ∀ {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Fintype (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Fintype (Y n)]
    (V : ∀ n, X n →+ X n) (W : ∀ n, Y n →+ Y n)
    (P : ∀ n, X n × Y n → ZMod N), (∀ n, Good ((V n).prodMap (W n)) d (P n)) →
    Rep N d u V (fun n x => 𝔼 y, ZMod.stdAddChar (P n (x,y)))

variable {N d : ℕ} [NeZero N] {u : Ultrafilter ℕ} {X : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Fintype (X n)]
  {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Fintype (Y n)]

lemma scalar_char {A : Type} [AddCommGroup A] (ann : ∀ a : A, N • a = 0)
    (χ : AddChar A ℂ) : ∃ φ : A →+ ZMod N, ∀ a, ZMod.stdAddChar (φ a) = χ a := by
  choose φ hφ using fun a => from_root (N:=N)
    (show χ a ^ N = 1 by rw [←χ.map_nsmul_eq_pow,ann,χ.map_zero_eq_one])
  have h (a b : A) : φ (a+b) = φ a + φ b := by
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_add_eq_mul,hφ,hφ,hφ,χ.map_add_eq_mul]
  exact ⟨packHom φ h,hφ⟩

lemma Means.table (h : Means N d u) {J : Type} [Fintype J]
    (V : ∀ n, X n →+ X n) (W : ∀ n, Y n →+ Y n)
    (Q : ∀ n, X n × Y n → J → ZMod N) (hQ : ∀ n, Good ((V n).prodMap (W n)) d (Q n))
    (θ : (J → ZMod N) → ℂ) : Rep N d u V (fun n x => 𝔼 y, θ (Q n (x,y))) := by
  simp_rw [show ∀ n x, (𝔼 y, θ (Q n (x,y))) =
    ∑ χ, (AddChar.complexBasis _).repr θ χ * law (fun y => Q n (x,y)) χ from
      fun n x => eval_law _ _]
  apply Rep.sum (F:=fun χ n x =>
    (AddChar.complexBasis _).repr θ χ * law (fun y => Q n (x,y)) χ)
  intro χ
  apply Rep.mul_left
  obtain ⟨φ,hφ⟩ := scalar_char (N:=N) (ZModModule.char_nsmul_eq_zero N) χ
  simpa only [law,mean,hφ] using h V W (fun n p => φ (Q n p)) (fun n => (hQ n).map φ)

lemma means_zero (N : ℕ) [NeZero N] (u : Ultrafilter ℕ) : Means N 0 u := by
  intro X Y _ _ _ _ V W P hp
  refine ⟨Unit,inferInstance,fun n _ _ => P n 0,fun v => ZMod.stdAddChar (v ()),
    fun _ => good_const _ _ _,?_⟩
  have he (n : ℕ) (x : X n × Y n) : P n x = P n 0 := by
    have h := (hp n).poly
    rw [Poly] at h
    exact h _ _
  simp [he]

end PolynomialSpectrum
