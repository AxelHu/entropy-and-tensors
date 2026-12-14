import PolynomialSpectrum.LiftRows
import PolynomialSpectrum.AxisShift

/-! One fresh axis for each character not already controlled by the lower factor. -/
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
  {R : U × V → A} {χ : AddChar A ℂ}

lemma Present.cancel (h : Present u P R) (hp : ∀ n, Split (d+1) (P n))
    (ax : ∀ n, ∀ x : X n, M • x = 0) (ay : ∀ n, ∀ y : Y n, M • y = 0)
    (aa : ∀ a : A, M • a = 0) (hc : ¬silent d u P ≤ charKernel χ) :
    ∃ (S T : Alphabet) (F : S.obj × T.obj → A) (g : ZMod M → A), Present u P F ∧
      (∀ t, g t ∈ silent d u P) ∧ law g χ = 0 ∧ law F = law R * law g := by
  rw [silent,sup_le_iff,not_and_or] at hc
  rcases hc with hx|hy
  · have ht : ¬∀ a ∈ horizontal d u P, χ a = 1 := fun hh => hx fun a ha => hh a ha
    push Not at ht
    obtain ⟨a,ha,hχ⟩ := ht
    obtain ⟨g,hg,hz,hm⟩ := h.horiz hp ax aa ha hχ
    refine ⟨{obj:=U × ZMod M},{obj:=V},_,g,hm,hg,hz,?_⟩
    rw [←law_product]
    exact law_equiv (Equiv.prodAssoc _ _ _ |>.trans
      ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)) |>.trans (Equiv.prodAssoc _ _ _).symm)
      _ _ (fun _ => rfl)
  · have ht : ¬∀ a ∈ vertical d u P, χ a = 1 := fun hh => hy fun a ha => hh a ha
    push Not at ht
    obtain ⟨a,ha,hχ⟩ := ht
    obtain ⟨g,hg,hz,hm⟩ := h.verti hp ay aa ha hχ
    refine ⟨{obj:=U},{obj:=V × ZMod M},_,g,hm,hg,hz,?_⟩
    rw [←law_product]
    exact law_equiv (Equiv.prodAssoc _ _ _).symm _ _ (fun _ => rfl)

lemma Present.finish (h : Present u P R) (hp : ∀ n, Split (d+1) (P n))
    (ax : ∀ n, ∀ x : X n, M • x = 0) (ay : ∀ n, ∀ y : Y n, M • y = 0)
    (aa : ∀ a : A, M • a = 0)
    (hr : ∀ χ : AddChar A ℂ, silent d u P ≤ charKernel χ → Fits u P R χ) :
    ModelAt u P := by
  have hall (s : Finset (AddChar A ℂ)) :
      ∃ (S T : Alphabet) (F : S.obj × T.obj → A), Present u P F ∧
        ∀ χ : AddChar A ℂ, χ ∈ s ∨ silent d u P ≤ charKernel χ → Fits u P F χ := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨{obj:=U},{obj:=V},R,h,fun χ hh => hr χ (by simpa using hh)⟩
    | @insert χ s _ ih =>
      obtain ⟨S,T,F,hf,hχ⟩ := ih
      by_cases hc : silent d u P ≤ charKernel χ
      · refine ⟨S,T,F,hf,fun ψ hh => hχ ψ ?_⟩
        rw [Finset.mem_insert] at hh
        rcases hh with (rfl|hs)|hj
        · exact Or.inr hc
        · exact Or.inl hs
        · exact Or.inr hj
      obtain ⟨S',T',F',g,hf',hg,hz,he⟩ := hf.cancel hp ax ay aa hc
      refine ⟨S',T',F',hf',?_⟩
      intro ψ hh
      rw [Fits,he,Pi.mul_apply]
      by_cases hv : silent d u P ≤ charKernel ψ
      · have e : law g ψ = 1 := by
          have h₁ (t : ZMod M) : ψ (g t) = 1 := hv (hg t)
          simp [law,mean,h₁]
        rw [e,mul_one]
        exact hχ ψ (Or.inr hv)
      have h₀ := silent_decay hp hv
      rcases Finset.mem_insert.mp (hh.resolve_right hv) with rfl|hs
      · rw [hz,mul_zero]
        exact h₀
      have e := tendsto_nhds_unique (hχ ψ (Or.inl hs)) h₀
      rw [e,zero_mul]
      exact h₀
  obtain ⟨S,T,F,hf,hχ⟩ := hall Finset.univ
  exact ⟨S,T,F,hf,fun χ => hχ χ (Or.inl (Finset.mem_univ χ))⟩

end PolynomialSpectrum
