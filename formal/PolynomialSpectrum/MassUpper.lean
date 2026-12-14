import PolynomialSpectrum.Joint
import PolynomialSpectrum.Upper

/-! Rationality and the upper derivative for arbitrary systems of additive polynomial equations. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


def actualMass (d : ℕ) : Set ℝ :=
  {r | ∃ (X A : Alphabet) (P : X.obj → A.obj), Poly d P ∧ mass P = r}

def zeros (d : ℕ) := closure (actualMass d)

def profiles (d N : ℕ) [NeZero N] :=
  cloud (d+1) (ZMod N) ∩ {μ | kernelConstant μ}

def projection {N : ℕ} [NeZero N] (μ : Law (ZMod N)) := (μ ZMod.stdAddChar).re

variable {d N : ℕ} [NeZero N] {r ε : ℝ}

lemma projection_cont (N : ℕ) [NeZero N] : Continuous (projection (N:=N)) :=
  Complex.continuous_re.comp (continuous_apply _)

lemma profiles_compact (d N : ℕ) [NeZero N] : IsCompact (profiles d N) :=
  (cloud_compact _ _).inter_right (kernel_closed _)

lemma mass_window (d : ℕ) (he : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N),
      Ioi ε ∩ zeros d ⊆ projection '' profiles d N := by
  let N := orderBound d ε
  haveI : NeZero N := ⟨(orderBound_pos d ε).ne'⟩
  refine ⟨N,inferInstance,isOpen_Ioi.inter_closure.trans
    (closure_minimal ?_ ((profiles_compact d N).image (projection_cont N)).isClosed)⟩
  rintro _ ⟨h,⟨X,A,P,hp,rfl⟩⟩
  obtain ⟨μ,hμ,hK,hc⟩ := represent_mass (N:=N) hp (exponent hp he (le_of_lt h))
  exact ⟨μ,⟨hμ,hK⟩,by simp [projection,hc]⟩

lemma zeros_nonneg (hr : r ∈ zeros d) : 0 ≤ r := by
  have h : actualMass d ⊆ Ici 0 := by
    rintro _ ⟨X,A,P,_,rfl⟩
    change 0 ≤ mass P
    unfold mass
    exact Finset.expect_nonneg fun _ _ => by split <;> norm_num
  exact closure_minimal h isClosed_Ici hr

theorem zeros_rational (hr : r ∈ zeros d) : ∃ q : ℚ, (q:ℝ) = r := by
  rcases (zeros_nonneg hr).eq_or_lt with h|h
  · exact ⟨0,by simpa using h⟩
  obtain ⟨N,t,hN⟩ := mass_window d (half_pos h)
  obtain ⟨μ,⟨hμ,hK⟩,rfl⟩ := hN ⟨half_lt_self h,hr⟩
  obtain ⟨k,f,rfl⟩ := realize (N:=N) (ZModModule.char_nsmul_eq_zero N) hμ
  obtain ⟨q,hq⟩ := coefficient_rat f hK ZMod.stdAddChar
  exact ⟨q,by simp [projection,←hq]⟩

theorem zeros_upper (d : ℕ) : stage (zeros (d+1)) (ω^(d:Rank)) ⊆ {0} := by
  intro r hr
  rcases (zeros_nonneg (stage_subset _ _ hr)).eq_or_lt with h|h
  · exact h.symm
  obtain ⟨N,t,hN⟩ := mass_window (d+1) (half_pos h)
  have hs := stage_neighborhood isOpen_Ioi hN _ ⟨half_lt_self h,hr⟩
  obtain ⟨μ,hμ,rfl⟩ := compact_stage_image (profiles_compact _ _) (projection_cont N) _ hs
  have he := faithful_vanish (d:=d) (A:=ZMod N) ZMod.injective_stdAddChar
    (stage_mono (show profiles (d+1) N ⊆ cloud (d+2) (ZMod N) from inter_subset_left) _ hμ)
  simp [projection,he]

#print axioms zeros_rational
#print axioms zeros_upper

end PolynomialSpectrum
