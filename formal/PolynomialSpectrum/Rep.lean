import PolynomialSpectrum.Vertical

/-! Bounded polynomial factors, up to a vanishing L¹ error. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


def Rep (N d : ℕ) [NeZero N] (u : Ultrafilter ℕ) {X : ℕ → Type}
    [∀ n, AddCommGroup (X n)] [∀ n, Fintype (X n)] (V : ∀ n, X n →+ X n) (f : ∀ n, X n → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (Q : ∀ n, X n → J → ZMod N) (θ : (J → ZMod N) → ℂ),
    (∀ n, Good (V n) d (Q n)) ∧
    Tendsto (fun n => 𝔼 x, ‖f n x - θ (Q n x)‖) u (𝓝 0)

variable {N d : ℕ} [NeZero N] {u : Ultrafilter ℕ} {X : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Fintype (X n)]
  {V : ∀ n, X n →+ X n} {f g : ∀ n, X n → ℂ}

lemma Rep.congr (h : Rep N d u V f) (he : ∀ᶠ n in u, ∀ x, f n x = g n x) :
    Rep N d u V g := by
  obtain ⟨J,t,Q,θ,hQ,hr⟩ := h
  refine ⟨J,t,Q,θ,hQ,hr.congr' ?_⟩
  filter_upwards [he] with n hn
  simp_rw [hn]

lemma Rep.null (e : Tendsto (fun n => 𝔼 x, ‖f n x‖) u (𝓝 0)) : Rep N d u V f :=
  ⟨Unit,inferInstance,fun _ _ => 0,fun _ => 0,fun _ => good_const _ _ _,by simpa using e⟩

lemma Rep.add (h : Rep N d u V f) (k : Rep N d u V g) :
    Rep N d u V (fun n x => f n x + g n x) := by
  obtain ⟨J,t,Q,θ,hQ,hr⟩ := h
  obtain ⟨I,s,R,φ,hR,hs⟩ := k
  refine ⟨J ⊕ I,inferInstance,fun n x => Sum.elim (Q n x) (R n x),
    fun v => θ (v ∘ Sum.inl) + φ (v ∘ Sum.inr),?_,?_⟩
  · intro n
    apply good_pi.mpr
    rintro (j|i)
    · exact good_pi.mp (hQ n) j
    · exact good_pi.mp (hR n) i
  · have H := hr.add hs
    rw [zero_add] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun _ => Finset.expect_nonneg fun _ _ => norm_nonneg _) ?_
    intro n
    dsimp only
    rw [←Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro x _
    rw [add_sub_add_comm]
    exact norm_add_le _ _

lemma Rep.mul_left (h : Rep N d u V f) (c : ℂ) :
    Rep N d u V (fun n x => c * f n x) := by
  obtain ⟨J,t,Q,θ,hQ,hr⟩ := h
  refine ⟨J,t,Q,fun z => c * θ z,hQ,?_⟩
  simp only [←mul_sub,norm_mul,←Finset.mul_expect]
  simpa using (tendsto_const_nhds (x:=‖c‖)).mul hr

lemma Rep.sum {I : Type} {F : I → ∀ n, X n → ℂ} (s : Finset I)
    (h : ∀ i, Rep N d u V (F i)) : Rep N d u V (fun n x => ∑ i ∈ s, F i n x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Rep.null
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Rep.phase (h : Rep N d u V f) {P : ∀ n, X n → ZMod N} (hp : ∀ n, Good (V n) d (P n)) :
    Rep N d u V (fun n x => f n x * ZMod.stdAddChar (P n x)) := by
  obtain ⟨J,t,Q,θ,hQ,hr⟩ := h
  refine ⟨Option J,inferInstance,fun n x => fun j => Option.elim j (P n x) (Q n x),
    fun v => θ (v ∘ some) * ZMod.stdAddChar (v none),?_,?_⟩
  · intro n
    apply good_pi.mpr
    rintro (_|j)
    · exact hp n
    · exact good_pi.mp (hQ n) j
  · change Tendsto (fun n => 𝔼 x, ‖f n x * ZMod.stdAddChar (P n x) -
      θ (Q n x) * ZMod.stdAddChar (P n x)‖) u (𝓝 0)
    simpa only [←sub_mul,norm_mul,AddChar.norm_apply,mul_one] using hr

end PolynomialSpectrum
