import FactorialThreshold.Orthogonal

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


variable [Finite K]

lemma fixed_polar (hc : Cap L (2*a)) (hF : ∀ f ∈ F, f ∈ L)
    (hR : ∀ f ∈ F, B ≤ polar f A) (hd : cod A ≤ d)
    (hj : 2*a*cod B ≤ b) :
    F.card ≤ Nat.card K ^ (b + d*d) := by
  have hh (p) (hp : p ∈ F.image (restrict2 B)) : p ∈ strip (cut B A) 2 := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    exact polar_restrict (hR f hf)
  have hi : (F.image (restrict2 B)).card ≤ Nat.card K ^ (d*d) := by
    apply (coset_bound (D := strip (cut B A) 2)
      (fun x hx y hy => (strip (cut B A) 2).sub_mem (hh x hx) (hh y hy))).trans
    rw [rank_strip]
    apply Nat.pow_le_pow_right Nat.card_pos
    let z := cod (cut B A)
    have hz : z ≤ d := by unfold z;have := cut_dim B A;omega
    have h0 := Nat.choose_succ_right_eq z 1
    rw [Nat.choose_one_right] at h0
    change z.choose 2 ≤ _
    nlinarith only [h0,Nat.mul_le_mul hz hz,Nat.mul_le_mul_left z (Nat.sub_le z 1),
      Nat.zero_le (z.choose 2)]
  rw [pow_add]
  apply mult_code F hi
  intro U hu hU
  refine le_trans ?_ (Nat.pow_le_pow_right Nat.card_pos ((hc B).trans ?_))
  · apply coset_bound
    intro f hf g hg
    refine ⟨L.sub_mem (hF _ (hu hf)) (hF _ (hu hg)),?_⟩
    change restrict2 B (f-g) = 0
    rw [map_sub,sub_eq_zero,hU f hf g hg]
  exact hj

/-- A fixed restriction to J determines its own radical R. Its full
orthogonal complement B contains J and consumes at most half of the
rank defect. This second restriction halves the leading cap term. -/
lemma fixed_core (hc : Cap L (2*a)) (hF : ∀ f ∈ F, f ∈ L)
    (hd : ∀ f ∈ F, arank f ≤ d) (hp : ∀ f ∈ F, 2*a*cod (polar f (core f J)) ≤ b)
    (hj : ∀ f ∈ F, J = S ⊔ rad f) (hh : ∀ f ∈ F, core f J = A) :
    F.card ≤ Nat.card K ^ (b + d*d + (d*d+2*d)) := by
  rcases F.eq_empty_or_nonempty with h0 | ⟨f,hf⟩
  · simp [h0]
  have h₀ : cod J ≤ d := by
    rw [hj f hf]
    exact (cod_antitone le_sup_right).trans (hd f hf)
  have h₁ : cod A ≤ d := by
    rw [←hh f hf]
    exact (cod_antitone (core_rad (show rad f ≤ J by rw [hj f hf];exact le_sup_right))).trans
      (hd f hf)
  let φ := fun g => polar g A
  have h₂ (g) (hg : g ∈ F) : J ≤ φ g := by
    unfold φ
    rw [←hh g hg]
    exact polar_of_core ..
  have hi : (F.image φ).card ≤ Nat.card K ^ (d*d + 2*d) := by
    refine sparse_enc ?_ ?_ h₀
    · intro B hB
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hB
      exact h₂ g hg
    intro B hB
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hB
    exact (cod_antitone (h₂ g hg)).trans h₀
  rw [pow_add]
  apply mult_code F hi
  intro U hu hU
  rcases U.eq_empty_or_nonempty with he|⟨g,hg⟩
  · simp [he]
  apply fixed_polar (B := φ g) hc (fun t ht => hF _ (hu ht))
    (fun t ht => (hU _ hg _ ht).le) h₁
  dsimp only [φ]
  rw [←hh g (hu hg)]
  exact hp g (hu hg)


end FactorialThreshold
end
