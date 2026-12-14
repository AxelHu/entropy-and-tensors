import BiasSpectrum.Threshold

/-! A common conductor bound by iterating a density estimate on
sections. No enumeration of the prime powers of phase values. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section


open scoped Classical BigOperators
variable {U A : Type} [AddCommGroup U] [Fintype U] [AddCommGroup A]
  {ε : ℝ} {m : U → U → U} {f : U → A}

lemma many_sections (S : AddSubgroup U) (v : U → ℝ) (hε : 0 < ε)
    (he : ε ≤ 𝔼 x, v x) (hu : ∀ x, v x ≤ 1)
    (hh : ∀ x, ε/2 ≤ v x → x ∈ S) : S.index ≤ ⌊2 / ε⌋₊ := by
  have h : ε ≤ 𝔼 x, ((if x ∈ S then (1:ℝ) else 0) + ε/2) := by
    refine he.trans (Finset.expect_le_expect ?_)
    intro x _
    by_cases hx : x ∈ S
    · rw [if_pos hx];linarith [hu x]
    · rw [if_neg hx,zero_add];exact le_of_not_ge (mt (hh x) hx)
  rw [Finset.expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card] at h
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    ←Fintype.card_subtype (fun x => x ∈ S)] at h
  have hS : (Fintype.card S : ℝ) * S.index = Fintype.card U := by
    exact_mod_cast (show Fintype.card S * S.index = Fintype.card U by
      simpa only [Nat.card_eq_fintype_card] using S.card_mul_index)
  have h' : ε/2 ≤ (Fintype.card S:ℝ) / Fintype.card U := by linarith
  have hc := (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp h'
  apply Nat.le_floor
  rw [le_div_iff₀ hε]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card S by positivity)
  rw [← hS] at hc
  nlinarith

def sectionKernel (h : LinearAt m f) (χ : AddChar A ℂ) (d : ℕ) : AddSubgroup U where
  carrier := {y | ∀ x, χ (d • f (m x y)) = 1}
  zero_mem' := by
    intro x
    have hh : f (m x 0) = 0 := map_zero (packHom (fun y => f (m x y)) (h x))
    rw [hh,smul_zero,χ.map_zero_eq_one]
  add_mem' := by
    intro y z hy hz x
    rw [h x y z,smul_add,χ.map_add_eq_mul,hy x,hz x,one_mul]
  neg_mem' := by
    intro y hy x
    have hh : f (m x (-y)) = -f (m x y) := map_neg (packHom (fun y => f (m x y)) (h x)) y
    rw [hh,smul_neg,χ.map_neg_eq_inv,hy x,inv_one]

lemma inflate [Fintype A] (h : LinearAt m f) (hm : Switch (flip m))
    (hs : ∀ x, m x x = x) (χ : AddChar A ℂ) (hε : 0 < ε) (hb : ε ≤ bias χ f)
    {d : ℕ} (hi : ∀ y, ε/2 ≤ bias χ (fun x => f (m x y)) →
      ∀ x, χ (d • f (m x y)) = 1) (x : U) :
    χ ((d * (⌊2 / ε⌋₊).factorial) • f x) = 1 := by
  let S := sectionKernel h χ d
  let v := fun y => bias χ (fun x => f (m x y))
  have he : ε ≤ 𝔼 y, v y := by
    unfold bias mean at hb
    rw [resample hm] at hb
    exact hb.trans (RCLike.norm_expect_le (K:=ℂ))
  have hh : ∀ y, v y ≤ 1 := fun y => law_le _ χ
  have hle := many_sections S v hε he hh hi
  have hpos : 0 < S.index := Nat.pos_of_mul_pos_left (by rw [S.card_mul_index];exact Nat.card_pos :
    0 < Nat.card S * S.index)
  have hmem : (⌊2 / ε⌋₊).factorial • x ∈ S := by
    obtain ⟨a,e⟩ := Nat.dvd_factorial hpos hle
    rw [e,mul_comm,mul_smul]
    exact S.nsmul_mem (S.nsmul_index_mem x) a
  have he' : f (m x ((⌊2 / ε⌋₊).factorial • x)) = (⌊2 / ε⌋₊).factorial • f x := by
    have hl := map_nsmul (packHom (fun y => f (m x y)) (h x)) (⌊2 / ε⌋₊).factorial x
    exact hl.trans (congrArg ((⌊2 / ε⌋₊).factorial • ·) (congrArg f (hs x)))
  rw [mul_smul,←he']
  exact hmem x

#print axioms inflate

end
end BiasSpectrum
