import WordSpectrum.Packet
import WordSpectrum.SensorKernel

/-! The Fourier moment equals a true identity probability upstairs or in a central quotient. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {G H A : Type} [Group G] [Group H] [AddCommGroup A] [Fintype G] [Fintype H]
  [Fintype A] {n m : ℕ} {φ : G → A}

lemma average_quotient {π : G → H} (hπ : Function.Surjective π)
    (h : ∀ a b, π (a*b) = π a * π b) (f : H → ℝ) :
    (𝔼 x, f (π x)) = 𝔼 y, f y := by
  have hl (a : H) : (𝔼 x, f (a * π x)) = 𝔼 x, f (π x) := by
    obtain ⟨g,rfl⟩ := hπ a
    apply Fintype.expect_equiv (Equiv.mulLeft g)
    intro x;rw [←h];rfl
  have hr (x : G) : (𝔼 a, f (a * π x)) = 𝔼 a, f a :=
    Fintype.expect_equiv (Equiv.mulRight (π x)) _ _ (fun _ => rfl)
  have he : (𝔼 a, 𝔼 x, f (a * π x)) = 𝔼 x, 𝔼 a, f (a * π x) :=
    Finset.expect_comm _ _ _
  simp only [hl,hr,Fintype.expect_const] at he
  exact he

theorem measured (r : Recipe n) (hs : Sensor n φ)
    (h : lowerCentralSeries G (n+1) = ⊥) (m : ℕ) :
    moment m (law (φ ∘ word r)) =
      𝔼 x : Fin m → Fin (n+1) → G, if φ (packet r x) = 0 then (1:ℝ) else 0 := by
  obtain ⟨X,f,hf,e⟩ := (hs.separate h r).genuine
  have hh := moment_fourier hf m
  rw [e] at hh
  have hz := zero_fourier (fun x : Fin m → Fin (n+1) → G => φ (packet r x))
  rw [packet_law hs r m] at hz
  simp only [Pi.pow_apply] at hz
  rw [← Complex.ofReal_inj,hh,hz,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    Complex.ofReal_div,Complex.ofReal_natCast]

lemma identity_probability (r : Recipe n) (hs : Sensor n φ)
    (h : lowerCentralSeries G (n+1) = ⊥) (m : ℕ)
    (he : ∀ g ∈ lowerCentralSeries G n, φ g = 0 ↔ g = 1) :
    moment m (law (φ ∘ word r)) = probability G r m := by
  rw [measured r hs h m,probability]
  simp only [he _ (packet_mem _ _)]

lemma quotient_probability (r : Recipe n) (hs : Sensor n φ)
    (h : lowerCentralSeries G (n+1) = ⊥) (m : ℕ) :
    moment m (law (φ ∘ word r)) ∈ groupSpectrum r m := by
  letI := hs.normal h
  letI : Fintype (G ⧸ hs.blind) := Fintype.ofFinite _
  let π := QuotientGroup.mk' hs.blind
  let p := spread m (spread (n+1) π)
  refine ⟨G ⧸ hs.blind,inferInstance,inferInstance,series_quotient _ (by rw [h];exact bot_le),?_⟩
  have hp : Function.Surjective p := spread_surj (spread_surj (QuotientGroup.mk'_surjective _) _) _
  have he : ∀ a b, p (a*b) = p a * p b := by
    intro a b;funext i j;exact map_mul π _ _
  rw [probability,←average_quotient hp he,measured r hs h m]
  apply Finset.expect_congr rfl
  intro x _
  unfold p
  rw [←packet_map]
  have hv : π (packet r x) = 1 ↔ φ (packet r x) = 0 :=
    (QuotientGroup.eq_one_iff _).trans (hs.blind_iff.trans
      (and_iff_right (packet_mem r x)))
  simp only [hv]

end WordSpectrum
