import NilpotentSystems.Envelope
import NilpotentSystems.Projection
import PolynomialSpectrum.Difference

/-! Conjugates of a safe element give an additive polynomial on the abelianization. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {G A : Type} [Group G] [AddCommGroup A] {a : G} {c n : ℕ}
  {H : Subgroup G} [H.Normal] {φ : G → A}

abbrev Base (G : Type) [Group G] := Additive (Abelianization G)

def ab (g : G) : Base G := Additive.ofMul (Abelianization.of g)

lemma ab_add (x y : G) : ab (x*y) = ab x + ab y := rfl

lemma ab_surj : Function.Surjective (ab : G → Base G) := by
  intro x
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (_root_.commutator G) x.toMul
  exact ⟨g,congrArg Additive.ofMul hg⟩

lemma Safe.at {x y : G} (hs : Safe a) (h : ab x = ab y) :
    x*a*x⁻¹ = y*a*y⁻¹ := by
  have hk : y⁻¹*x ∈ Abelianization.of.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,Additive.ofMul.injective h,inv_mul_cancel]
  rw [Abelianization.ker_of] at hk
  have he := Subgroup.mem_centralizer_iff.mp hs _ hk
  have ht := congrArg (fun b => y*b*x⁻¹) he
  simpa [← mul_assoc] using (show y * (y⁻¹*x*a) * x⁻¹ = y * (a*(y⁻¹*x)) * x⁻¹ from ht)

lemma read_bracket (hr : Reads H φ) (ha : a ∈ H) (x y : G) :
    φ (x * ⁅y,a⁆ * x⁻¹) = φ (x*y*a*(x*y)⁻¹) - φ (x*a*x⁻¹) := by
  rw [← hr.sub ((inferInstance : H.Normal).conj_mem _ ha _) ((inferInstance : H.Normal).conj_mem _ ha _)]
  simp [commutatorElement_def,mul_assoc]

lemma orbit_degree (hc : lowerCentralSeries G (n+c) = ⊥) (ha : a ∈ layer G n)
    (hu : a ∈ H) (hr : Reads H φ) {P : Base G → A}
    (he : ∀ x, P (ab x) = φ (x*a*x⁻¹)) : Poly c P := by
  induction c generalizing n P a with
  | zero =>
    rw [Poly]
    intro u v
    obtain ⟨x,rfl⟩ := ab_surj u
    obtain ⟨y,rfl⟩ := ab_surj v
    have h (g : G) : g*a*g⁻¹ = a := by
      have hb : ⁅g,a⁆ ∈ layer G (1+n) :=
        layer_bracket _ _ _ (commutator_mem_commutator (mem_top _) ha)
      rw [Nat.add_zero] at hc
      rw [layer,Nat.add_comm,Nat.add_sub_cancel,hc,Subgroup.mem_bot] at hb
      exact mul_inv_eq_one.mp hb
    rw [he,he,h,h]
  | succ c ih =>
    apply poly_succ.mpr
    intro v
    obtain ⟨y,rfl⟩ := ab_surj v
    have hl : ⁅y,a⁆ ∈ layer G (1+n) :=
      layer_bracket _ _ _ (commutator_mem_commutator (mem_top _) ha)
    have hk : ⁅y,a⁆ ∈ H := mul_mem ((inferInstance : H.Normal).conj_mem _ hu _) (inv_mem hu)
    apply ih (by rwa [show 1+n+c=n+(c+1) by omega]) hl hk
    intro x
    rw [diff,← ab_add,he,he,read_bracket hr hu]

end NilpotentSystems
