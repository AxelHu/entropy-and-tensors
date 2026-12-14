import WordSpectrum.Spectra

/-! For the unrestricted spectrum one nonvanishing prime suffices, whatever the symbol content. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d k m p : ℕ} {c : Symbol k}

lemma one_prime (hc : c ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ σ, (c σ : ZMod p) ≠ 0 := by
  obtain ⟨σ,hσ⟩ := Function.ne_iff.mp hc
  change c σ ≠ 0 at hσ
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes ((c σ).natAbs+1)
  refine ⟨p,h,σ,?_⟩
  intro he
  have h₁ := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  have hd : p ∣ (c σ).natAbs := by simpa using h₁
  exact Nat.not_le_of_lt hp (Nat.le_of_dvd (Int.natAbs_pos.mpr hσ) hd)

lemma normalize [Fact p.Prime] {σ} (hσ : (c σ : ZMod p) ≠ 0) :
    ∃ b : Symbol k, Primitive b ∧ ∀ n : ℕ,
      generated b (Fin n → ZMod p) ⊆ generated c (Fin n → ZMod p) := by
  let z : ℤ := ((c σ : ZMod p)⁻¹).val
  let b : Symbol k := fun τ => if τ = σ then 1 else c τ * z
  have hb (τ) : (b τ : ZMod p) = (c τ : ZMod p) * (z : ZMod p) := by
    by_cases h : τ = σ
    · subst τ;simp [b,z,mul_inv_cancel₀ hσ]
    simp [b,h]
  refine ⟨b,?_,?_⟩
  · intro q hq
    haveI : Fact q.Prime := ⟨hq⟩
    exact ⟨σ,by simp [b]⟩
  · rintro n _ ⟨X,f,hf,rfl⟩
    let g := fun x => z • f x
    have hg : Multi g := by
      intro i x y w
      simp only [g,hf i x y w,smul_add]
    have e : applySymbol b f = applySymbol c g := by
      funext x
      apply Finset.sum_congr rfl
      intro τ _
      funext i
      simp only [g,Pi.smul_apply]
      simp only [zsmul_eq_mul,hb,mul_assoc]
    rw [e]
    exact generated_mem c hg

theorem pool_nonzero {c : Symbol (d+2)} (hc : c ≠ 0) (hm : 0 < m) :
    exactRank (d+1) (pool c m) := by
  obtain ⟨p,hp,σ,hσ⟩ := one_prime hc
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb,h⟩ := normalize hσ
  apply ceiling (pool_sub c hm)
  apply powers_zero hp
  intro n
  have he := final_moment (A:=Fin n → ZMod p) hb hm
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    prime_length_pow hp,Nat.cast_pow,←inv_pow] at he
  have hi : moment m '' generated b (Fin n → ZMod p) ⊆ pool c m :=
    (image_mono (h n)).trans (fixed_sub _ _)
  apply stage_mono (closure_mono hi) _
  rw [he]
  exact mem_singleton _

theorem group_nonzero (r : Recipe (d+1)) (hr : symbol r ≠ 0) (hm : 0 < m) :
    exactRank (d+1) (groupSpectrum r m) := by
  apply ceiling (group_ceiling r hm)
  apply stage_mono (closure_mono (embed_packets r m)) _
  rw [(pool_nonzero hr hm).2.1]
  exact mem_singleton _

end WordSpectrum
