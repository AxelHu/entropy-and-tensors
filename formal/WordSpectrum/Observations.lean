import WordSpectrum.Sensor

/-! Observed laws on genuine groups, without replacing their word values by formal variables. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {n : ℕ} {G H A : Type} [Group G] [Group H] [AddCommGroup A]

def observations (r : Recipe n) (A : Type) [AddCommGroup A] : Set (Law A) :=
  {μ | ∃ (G : Type) (_ : Group G) (_ : Fintype G) (φ : G → A),
    lowerCentralSeries G (n+1) = ⊥ ∧ Sensor n φ ∧ law (φ ∘ word r) = μ}

lemma observed_mem [Fintype G] (r : Recipe n) {φ : G → A}
    (h : lowerCentralSeries G (n+1) = ⊥) (hs : Sensor n φ) :
    law (φ ∘ word r) ∈ observations r A := ⟨G,_,_,φ,h,hs,rfl⟩

lemma observed_sub (r : Recipe n) : observations r A ⊆ genuine (Fin (n+1)) A := by
  rintro _ ⟨G,_,_,φ,h,hs,rfl⟩
  exact (hs.separate h r).genuine

def combined (φ : G → A) (ψ : H → A) (a : G × H) := φ a.1 + ψ a.2

lemma combined_sensor {φ : G → A} {ψ : H → A} (hs : Sensor n φ) (ht : Sensor n ψ) :
    Sensor n (combined φ ψ) := by
  intro x hx y hy
  rw [lowerCentralSeries_prod] at hx hy
  simp only [combined,Prod.fst_mul,Prod.snd_mul,hs _ hx.1 _ hy.1,ht _ hx.2 _ hy.2]
  abel

lemma observed_mul {r : Recipe n} {μ ν : Law A}
    (hμ : μ ∈ observations r A) (hν : ν ∈ observations r A) : μ*ν ∈ observations r A := by
  obtain ⟨G,_,_,φ,hG,hφ,rfl⟩ := hμ
  obtain ⟨H,_,_,ψ,hH,hψ,rfl⟩ := hν
  have h : lowerCentralSeries (G × H) (n+1) = ⊥ := by
    rw [lowerCentralSeries_prod,hG,hH,Subgroup.bot_prod_bot]
  let e : (Fin (n+1) → G × H) ≃ (Fin (n+1) → G) × (Fin (n+1) → H) :=
    ⟨fun x => (fun i => (x i).1,fun i => (x i).2),
      fun w i => (w.1 i,w.2 i),fun _ => rfl,fun _ => rfl⟩
  have he : law (combined φ ψ ∘ word r) = law (φ ∘ word r) * law (ψ ∘ word r) := by
    rw [←law_product]
    apply law_equiv e
    intro x
    exact congrArg₂ (·+·) (congrArg φ (word_map (MonoidHom.fst G H) r x))
      (congrArg ψ (word_map (MonoidHom.snd G H) r x))
  rw [← he]
  exact observed_mem r h (combined_sensor hφ hψ)

end WordSpectrum
