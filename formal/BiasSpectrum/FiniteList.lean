import BiasSpectrum.Recode

/-! Finite alphabet bounds give actual finite lists of refined models,
not merely well-founded reduction for each realization separately. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

namespace Model
variable (M : Model κ A N)

def LocalInverse : Prop :=
  ∀ (s : Slot κ), 2 ≤ s.val.card → ∀ ψ : AddChar (M.H s).obj ℂ, ψ ≠ 0 →
    ∀ ε : ℝ, 0 < ε → ∃ V : Space N,
      ∀ (n : κ → ℕ) (F : M.Atoms n), M.tested F → ε ≤ bias ψ (F s) →
      ∃ (L : AddSubgroup (M.H s).obj) (D : Tags N n V.obj) (G : (Slot κ → V.obj) → (M.H s).obj),
        primeLength (Fintype.card L) < M.cost s ∧ Realizes (H:=fun _ => V.obj) D ∧
        Respect (J:=fun _ => V.obj) s G ∧
        (∀ t, s.val.card ≤ t.val.card → ∀ x, D t x = 0) ∧
        ∀ x, F s x - G (assemble (H:=fun _ => V.obj) D x) ∈ L

lemma step_of_inverse (hi : M.LocalInverse) : M.Step := by
  intro s hs ψ hψ ε hε
  obtain ⟨V,hV⟩ := hi s hs ψ hψ ε hε
  let Q := M.Environment V.obj ×
    {G : (Slot κ → V.obj) → (M.H s).obj // Respect (J:=fun _ => V.obj) s G}
  let out : Q → Model κ A N := fun p => enlarged p.1 V.ann p.2.property
  haveI : Finite Q := by unfold Q Environment;infer_instance
  letI := Fintype.ofFinite Q
  let S := (Finset.univ.image out).filter M.Smaller
  refine ⟨S,fun L hL => (Finset.mem_filter.mp hL).2,?_⟩
  intro n F hf hb
  obtain ⟨L,D,G,hL,hd,hg,hz,h⟩ := hV n F hf hb
  obtain ⟨E,he,ha⟩ := recode hf.1 hd hg hs L hz h V.ann hL
  let p : Q := (E,⟨G,hg⟩)
  exact ⟨out p,Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,he⟩,ha⟩

#print axioms step_of_inverse
end Model


end
end BiasSpectrum
