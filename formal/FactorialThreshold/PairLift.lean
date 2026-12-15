import FactorialThreshold.Half

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


variable [Finite K] {p : Alt K S 2}

lemma tag_cost (hc : Cap L (2*a)) (hF : ∀ f ∈ F, f ∈ L)
    (hd : ∀ f ∈ F, arank f ≤ d)
    (hk : ∀ f ∈ F, 2*a*cod (polar f (core f (S ⊔ rad f))) ≤ b)
    (he : ∀ f ∈ F, restrict2 S f = p) (hj : ∀ f ∈ F, J = S ⊔ rad f) :
    F.card ≤ Nat.card K ^ (b+d*d+(d*d+2*d)+cod S*arank p) := by
  let P := rad p
  obtain ⟨x,hx⟩ : ∃ x, pull P.mkQ 2 x = p := blade p
  have h (f) (hf : f ∈ F) : cut S (rad f) ≤ P :=
    (rad_cut S f).trans (by rw [he f hf])
  choose! z hz hs using fun f hf => factor_through (rad f) S P (h f hf)
  have hh : (F.image z).card ≤ Nat.card K ^ (cod S * arank p) := by
    refine affine_size (S := S) ?_
    intro r hr t ht y
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hr
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
    rw [hz f hf,hz g hg]
  rw [pow_add]
  apply mult_code F hh
  intro U hu hU
  rcases U.eq_empty_or_nonempty with h0|⟨g,hg⟩
  · simp [h0]
  apply fixed_core (A := core g J) (S := S) hc (fun f hf => hF _ (hu hf))
    (fun f hf => hd _ (hu hf)) (fun f hf => by rw [hj f (hu hf)]; exact hk _ (hu hf))
    (fun f hf => hj _ (hu hf))
  intro f hf
  rw [core,core,
    read_restriction x hx (he f (hu hf)) (z f) (hz f (hu hf)) (hs f (hu hf)) (hj f (hu hf)).le,
    read_restriction x hx (he g (hu hg)) (z g) (hz g (hu hg)) (hs g (hu hg)) (hj g (hu hg)).le,
    hU f hf g hg]

lemma lift_debit (hc : Cap L (2*a)) (hF : ∀ f ∈ F, f ∈ L)
    (hd : ∀ f ∈ F, arank f ≤ d) (he : ∀ f ∈ F, restrict2 S f = p) (hp : arank p ≤ d)
    (hk : ∀ f ∈ F, 2*a*cod (polar f (core f (S ⊔ rad f))) ≤ b) :
    F.card ≤ Nat.card K ^ (b+(2*cod S+4+2*d)*d) := by
  let φ := fun f => S ⊔ rad f
  have hj (f) (hf : f ∈ F) : cod (φ f) ≤ d := (cod_antitone le_sup_right).trans (hd f hf)
  have hh : (F.image φ).card ≤ Nat.card K ^ (cod S*d+2*d) := by
    refine sparse_enc ?_ ?_ le_rfl
    · intro J hJ
      obtain ⟨f,_,rfl⟩ := mem_image.mp hJ
      exact le_sup_left
    intro J hJ
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hJ
    exact hj f hf
  rw [show b+(2*cod S+4+2*d)*d = (b+d*d+(d*d+2*d)+cod S*d)+(cod S*d+2*d) by ring,pow_add]
  apply mult_code F hh
  intro U hu hU
  rcases U.eq_empty_or_nonempty with h0|⟨f,hf⟩
  · simp [h0]
  apply (tag_cost (F := U) (J := φ f) hc (fun g hg => hF _ (hu hg))
    (fun g hg => hd _ (hu hg)) (fun g hg => hk _ (hu hg))
    (fun g hg => he _ (hu hg)) (fun g hg => hU f hf g hg)).trans
  exact Nat.pow_le_pow_right Nat.card_pos (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _)


end FactorialThreshold
end
