import ExteriorSieve.Nonfree

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {j n T : ℕ} {H : ι → Submodule K (Fin n → K)}

abbrev Full (K : Type) [Field K] (n : ℕ) (W : Type) [AddCommGroup W] [Module K W] :=
  {f : (Fin n → K) →ₗ[K] W // Surjective f}

def Grass (K : Type) [Field K] (n r : ℕ) :=
  {A : Submodule K (Fin n → K) // cod A = r}

variable [FiniteDimensional K W]

def coord (L : Grass K n (finrank K W)) :=
  LinearEquiv.ofFinrankEq ((Fin n → K) ⧸ L.val) W (R := K) L.property

def sendFrame (L : Grass K n (finrank K W)) (e : W ≃ₗ[K] W) : Full K n W :=
  ⟨(e.toLinearMap.comp ((coord L).toLinearMap.comp L.val.mkQ)),
    e.surjective.comp ((coord L).surjective.comp L.val.mkQ_surjective)⟩

lemma which (L : Grass K n (finrank K W)) (e : W ≃ₗ[K] W) :
    (sendFrame L e).val.ker = L.val := by
  unfold sendFrame
  simp only [LinearEquiv.ker_comp,Submodule.ker_mkQ]

lemma frame_injective (L : Grass K n (finrank K W)) : Injective (sendFrame L) := by
  intro e f h
  apply LinearEquiv.ext
  intro w
  obtain ⟨x,rfl⟩ := ((coord L).surjective.comp L.val.mkQ_surjective) w
  exact DFunLike.congr_fun (congrArg Subtype.val h) x

lemma frame_bij :
    Bijective (fun p : Grass K n (finrank K W) × (W ≃ₗ[K] W) => sendFrame p.1 p.2) := by
  constructor
  · rintro ⟨L,e⟩ ⟨M,f⟩ h
    change sendFrame L e = sendFrame M f at h
    have he : L = M := Subtype.ext (by rw [←which L e,←which M f,h])
    subst M
    rw [frame_injective _ h]
  · rintro ⟨f,s⟩
    let z := f.quotKerEquivOfSurjective s
    let L : Grass K n (finrank K W) := ⟨f.ker,z.finrank_eq⟩
    refine ⟨⟨L,(coord L).symm.trans z⟩,Subtype.ext (LinearMap.ext fun x => ?_)⟩
    change z ((coord L).symm (coord L (L.val.mkQ x))) = f x
    rw [LinearEquiv.symm_apply_apply]
    exact f.quotKerEquivOfSurjective_apply_mk s x

lemma frame_card [Finite K] [Finite W] :
    Nat.card (Grass K n (finrank K W)) * Nat.card (W ≃ₗ[K] W) =
      Nat.card (Full K n W) := by
  rw [←Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ frame_bij)

end ExteriorSieve
end
