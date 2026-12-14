import WordSpectrum.Observations
import WordSpectrum.Readout
import WordSpectrum.Expand
import WordSpectrum.Complete

/-! Realization over every finite abelian target, via synchronized upper unitriangular matrices. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {n d N : ℕ} {A : Type} [AddCommGroup A]

lemma free_realization [NeZero N] [Module (ZMod N) A] {I : Type} [Fintype I] [DecidableEq I]
    {f : (Fin (n+1) → I → ZMod N) → A} (hf : Multi f) (r : Recipe n) :
    law (applySymbol (symbol r) f) ∈ observations r A := by
  let G := pathGroup (n+1) I (ZMod N)
  letI : Fintype G := Fintype.ofFinite G
  have he : sense f ∘ word r = applySymbol (symbol r) f ∘ spread (n+1) readLabel :=
    funext ((sense_sensor f).expand r readLabel f (sense_nested hf))
  have h := observed_mem r (upper.class_bound (G:=G) path_upper) (sense_sensor f)
  rw [he,spread_law label_surj label_mul] at h
  exact h

variable [Fintype A]

theorem realization (r : Recipe n) : generated (symbol r) A ⊆ observations r A := by
  rintro _ ⟨W,f,hf,rfl⟩
  let q := Fintype.card A * Fintype.card W.obj
  haveI : NeZero q := ⟨Nat.mul_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero⟩
  have ha : ∀ z : A, q • z = 0 := by
    intro z
    rw [show q = Fintype.card W.obj * Fintype.card A by exact Nat.mul_comm _ _,
      mul_smul,card_nsmul_eq_zero,smul_zero]
  have hx : ∀ z : W.obj, q • z = 0 := by
    intro z;unfold q;rw [mul_smul,card_nsmul_eq_zero,smul_zero]
  letI := AddCommGroup.zmodModule ha
  rw [←pull_law (symbol r) (Free.cover hx) (Free.cover_surjective hx) f]
  exact free_realization (pull_multi (Free.cover hx) hf) r

lemma group_family (r : Recipe (d+1)) : Family (symbol r) (observations r A) :=
  ⟨observed_sub r,fun _ hμ _ hν => subset_closure (observed_mul hμ (realization r hν))⟩

theorem group_stabilizers (r : Recipe (d+1)) (hr : Primitive (symbol r)) (j : ℕ) :
    stage (closure (observations r A)) (ω^(d:Rank)*j) =
      {μ ∈ closure (observations r A) | j ≤ primeLength (Nat.card (stabilizer μ))} :=
  (group_family r).stable hr j

lemma observed_nonempty (r : Recipe n) : (observations r A).Nonempty := by
  let f : (Fin (n+1) → ZMod 1) → A := fun _ => 0
  exact ⟨_,realization r (generated_mem _ (f:=f) fun _ _ _ _ => (zero_add _).symm)⟩

theorem group_final (r : Recipe (d+1)) (hr : Primitive (symbol r)) {m : ℕ} (hm : 0 < m) :
    stage (closure (moment m '' observations r A)) (ω^(d:Rank)*primeLength (Nat.card A)) =
      {(Fintype.card A:ℝ)⁻¹} :=
  (group_family r).last_moment hr (observed_nonempty r) hm

end WordSpectrum
