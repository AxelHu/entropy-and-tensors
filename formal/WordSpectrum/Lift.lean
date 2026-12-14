import WordSpectrum.Compose

/-! Preserving one common input and the permutation operator when lifting coefficients. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {k : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma generated_lift [NeZero k] (c : Symbol k) [Fintype A] (π : A →+ B)
    (hπ : Function.Surjective π) {ν : Law B} (hν : ν ∈ generated c B) :
    ∃ μ ∈ generated c A, forward π μ = ν := by
  obtain ⟨W,f,hf,rfl⟩ := hν
  let N := Fintype.card A * Fintype.card W.obj
  haveI : NeZero N := ⟨Nat.mul_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero⟩
  have ha : ∀ z : A, N • z = 0 := by
    intro z
    rw [show N = Fintype.card W.obj * Fintype.card A by exact Nat.mul_comm _ _,
      mul_smul,card_nsmul_eq_zero,smul_zero]
  have hx : ∀ z : W.obj, N • z = 0 := by
    intro z; unfold N; rw [mul_smul,card_nsmul_eq_zero,smul_zero]
  let e := Free.cover hx
  let g := f ∘ allSlots k e
  have hv : Free.Multi (n:=fun _ : Fin k => Fintype.card W.obj)
      (Finset.univ : Finset (Fin k)) (N:=N) g :=
    ⟨fun i _ => pull_multi e hf i,by simp⟩
  letI := AddCommGroup.zmodModule ha
  have hb : ∀ z : B, N • z = 0 := by
    intro z
    obtain ⟨a,rfl⟩ := hπ z
    rw [←map_nsmul,ha,map_zero]
  letI := AddCommGroup.zmodModule hb
  obtain ⟨u,hu,he⟩ := Free.lift_multi π hπ hv
  have hl : π ∘ applySymbol c u = applySymbol c g := by
    rw [← show applySymbol c (π ∘ u) = π ∘ applySymbol c u from funext (apply_forward c π u),
      show π ∘ u = g from funext he]
  refine ⟨_,generated_mem c (f:=u) (fun i => hu.1 i (Finset.mem_univ _)),?_⟩
  change law (π ∘ applySymbol c u) = _
  rw [hl]
  exact pull_law c e (Free.cover_surjective hx) f

end WordSpectrum
