import PolynomialSpectrum.Strong
import PolynomialSpectrum.Split

/-! Exact lower-degree finite factors stable under marked substitutions. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


def Coded (d : ℕ) (u : Ultrafilter ℕ) {X : ℕ → Type}
    [∀ n, AddCommGroup (X n)] (V : ∀ n, X n →+ X n) (f : ∀ n, X n → ℂ) : Prop :=
  ∃ (B : Alphabet) (Q : ∀ n, X n → B.obj) (θ : B.obj → ℂ),
    (∀ n, Good (V n) d (Q n)) ∧ ∀ᶠ n in u, ∀ x, f n x = θ (Q n x)

variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {V : ∀ n, X n →+ X n} {W : ∀ n, Y n →+ Y n}
  {f g : ∀ n, X n → ℂ} {A : Type} [AddCommGroup A] [Fintype A]

lemma Coded.of_good {P : ∀ n, X n → A} (hp : ∀ n, Good (V n) d (P n))
    (θ : A → ℂ) : Coded d u V (fun n x => θ (P n x)) :=
  ⟨{obj:=A},P,θ,hp,Eventually.of_forall fun _ _ => rfl⟩

lemma Coded.congr (h : Coded d u V f) (e : ∀ n x, f n x = g n x) :
    Coded d u V g := (funext fun n => funext (e n) : f = g) ▸ h

lemma Coded.div (h : Coded d u V f) (k : Coded d u V g) :
    Coded d u V (fun n x => f n x / g n x) := by
  obtain ⟨A,P,θ,hp,he⟩ := h
  obtain ⟨B,Q,φ,hq,hf⟩ := k
  refine ⟨{obj:=A.obj × B.obj},fun n x => (P n x,Q n x),fun p => θ p.1 / φ p.2,
    fun n => (hp n).pair (hq n),?_⟩
  filter_upwards [he,hf] with n hn hm x
  rw [hn,hm]

lemma Coded.pull (h : Coded d u V f) (φ : ∀ n, Y n →+ X n)
    (hv : ∀ n x, φ n (W n x) = V n (φ n x)) :
    Coded d u W (fun n x => f n (φ n x)) := by
  obtain ⟨B,Q,θ,hq,he⟩ := h
  refine ⟨B,fun n x => Q n (φ n x),θ,fun n => (hq n).pull (φ n) (hv n),?_⟩
  filter_upwards [he] with n hn x
  exact hn _

variable [∀ n, Fintype (X n)]

lemma coded_of_bias {P : ∀ n, X n → A} (hp : ∀ n, Good (V n) (d+1) (P n))
    {χ : AddChar A ℂ} (hb : ¬Tendsto (fun n => bias χ (P n)) u (𝓝 0)) :
    Coded d u V (fun n x => χ (P n x)) := by
  let N := Fintype.card A
  haveI : NeZero N := ⟨Fintype.card_ne_zero⟩
  obtain ⟨φ,hφ⟩ := scalar_char (N:=N) (fun _ : A => card_nsmul_eq_zero) χ
  have hn : ¬Tendsto (fun n => bias ZMod.stdAddChar (fun x => φ (P n x))) u (𝓝 0) := by
    simpa only [bias,mean,hφ] using hb
  obtain ⟨J,t,Q,θ,hq,he⟩ := strong N d u V _ (fun n => (hp n).map φ) hn
  refine ⟨{obj:=J → ZMod N},Q,fun v => ZMod.stdAddChar (θ v),hq,?_⟩
  filter_upwards [he] with n hx x
  rw [←hφ,hx]

omit [∀ n, Fintype (X n)] [Fintype A] in
lemma Coded.char_sub {P Q : ∀ n, X n → A} {χ : AddChar A ℂ}
    (h : Coded d u V (fun n x => χ (P n x)))
    (k : Coded d u V (fun n x => χ (Q n x))) :
    Coded d u V (fun n x => χ (P n x - Q n x)) :=
  (h.div k).congr fun _ _ => (χ.map_sub_eq_div _ _).symm

end PolynomialSpectrum
