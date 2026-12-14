import PolynomialSpectrum.FiniteModel

/-! A model-size-dependent tolerance and a uniform restriction principle for closed constraints. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {M : ℕ} [NeZero M] (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A]

theorem adaptive (O : ℕ → Law A → Set (Law A))
    (ho : ∀ k μ, O k μ ∈ 𝓝 μ) :
    ∃ K : ℕ, ∀ (X Y : Alphabet) (P : X.obj × Y.obj → A),
      (∀ x : X.obj, M • x = 0) → (∀ y : Y.obj, M • y = 0) → Split d P →
      ∃ (U V : Alphabet) (R : U.obj × V.obj → A),
        Occurs P R ∧ Nat.card (U.obj × V.obj) ≤ K ∧
          law P ∈ O (Nat.card (U.obj × V.obj)) (law R) := by
  by_contra! hn
  choose X Y P hx hy hp h using hn
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨U,V,R,hr,hf⟩ := finite_model (P:=P) (X:=fun n => (X n).obj)
    (Y:=fun n => (Y n).obj) hx hy hp u
  let k := Nat.card (U.obj × V.obj)
  have ht : Tendsto (fun n => law (P n)) u (𝓝 (law R)) := tendsto_pi_nhds.mpr hf
  obtain ⟨n,he,hk,hn⟩ := (hr.and (((eventually_ge_atTop k).filter_mono
    (Ultrafilter.of_le _)).and (ht.eventually (ho k (law R))))).exists
  exact h n U V R he hk hn

theorem closed_constraint (C : Set (Law A)) (hc : IsClosed C) :
    ∃ K : ℕ, ∀ (X Y : Alphabet) (P : X.obj × Y.obj → A),
      (∀ x : X.obj, M • x = 0) → (∀ y : Y.obj, M • y = 0) → Split d P → law P ∈ C →
      ∃ (U V : Alphabet) (R : U.obj × V.obj → A),
        Occurs P R ∧ Nat.card (U.obj × V.obj) ≤ K ∧ law R ∈ C := by
  let O (_ : ℕ) (μ : Law A) := if μ ∈ C then (univ : Set (Law A)) else Cᶜ
  have ho (k : ℕ) (μ : Law A) : O k μ ∈ 𝓝 μ := by
    unfold O
    split
    · exact univ_mem
    next h => exact hc.isOpen_compl.mem_nhds h
  obtain ⟨K,h⟩ := adaptive (M:=M) d A O ho
  refine ⟨K,?_⟩
  intro X Y P hx hy hp hC
  obtain ⟨U,V,R,hr,hk,he⟩ := h X Y P hx hy hp
  refine ⟨U,V,R,hr,hk,?_⟩
  by_contra hn
  rw [show O (Nat.card (U.obj × V.obj)) (law R) = Cᶜ from if_neg hn] at he
  exact he hC

#print axioms adaptive
#print axioms closed_constraint

end PolynomialSpectrum
