import PolynomialSpectrum.Bundle

/-! Independent and linear obstructions on a marked block. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {A : Type} [AddCommGroup A] {P : ∀ n, X n × Y n → A}

abbrev marks (X Y : ℕ → Type) [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)] :=
  fun n => vert (X n) (Y n)

def horizontal (d : ℕ) (u : Ultrafilter ℕ) (P : ∀ n, X n × Y n → A) :=
  quiet d u (marks X Y) (fun n => leftPart (P n))

def vertical (d : ℕ) (u : Ultrafilter ℕ) (P : ∀ n, X n × Y n → A) :=
  quiet d u (marks X Y) (fun n => slope (P n))

def silent (d : ℕ) (u : Ultrafilter ℕ) (P : ∀ n, X n × Y n → A) :=
  horizontal d u P ⊔ vertical d u P

lemma silent_kills {χ : AddChar A ℂ}
    (h : Coded d u (marks X Y) (fun n x => χ (P n x))) : silent d u P ≤ charKernel χ := by
  have hl : Coded d u (marks X Y) (fun n x => χ (leftPart (P n) x)) :=
    h.pull (fun n => (AddMonoidHom.id (X n)).prodMap (0 : Y n →+ Y n)) (fun _ _ => rfl)
  exact sup_le (fun _ hx => quiet_kills hx χ hl)
    (fun _ hx => quiet_kills hx χ (h.char_sub hl))

variable [Fintype A]

lemma silent_bundle (d : ℕ) (u : Ultrafilter ℕ) (P : ∀ n, X n × Y n → A) :
    ∃ (B : Alphabet) (Q : ∀ n, X n × Y n → B.obj) (θ : B.obj → A),
      (∀ n, Split d (Q n)) ∧
      ∀ᶠ n in u, ∀ x, P n x - θ (Q n x) ∈ silent d u P := by
  obtain ⟨B,Q,θ,hq,he⟩ := bundle d u (marks X Y) (fun n => leftPart (P n))
  obtain ⟨C,R,φ,hr,hf⟩ := bundle d u (marks X Y) (fun n => slope (P n))
  refine ⟨{obj:=B.obj × C.obj},fun n x => (Q n x,R n x),fun z => θ z.1 + φ z.2,
    fun n => (hq n).pair (hr n),?_⟩
  filter_upwards [he,hf] with n hn hm x
  have hy : leftPart (P n) x - θ (Q n x) ∈ silent d u P :=
    (show horizontal d u P ≤ silent d u P from le_sup_left) (hn x)
  have hz : slope (P n) x - φ (R n x) ∈ silent d u P :=
    (show vertical d u P ≤ silent d u P from le_sup_right) (hm x)
  convert (silent d u P).add_mem hy hz using 1
  simp only [leftPart,slope]
  abel

lemma silent_decay [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
    (hp : ∀ n, Split (d+1) (P n)) {χ : AddChar A ℂ}
    (h : ¬silent d u P ≤ charKernel χ) :
    Tendsto (fun n => law (P n) χ) u (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact of_not_not (fun hn => h (silent_kills
    (coded_of_bias (V:=marks X Y) hp hn)))

end PolynomialSpectrum
