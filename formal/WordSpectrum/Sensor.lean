import WordSpectrum.Factor
import WordSpectrum.Recipes

/-! A sensor need only be additive on the final layer; no splitting of that layer is assumed. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {G A : Type} [Group G] [AddCommGroup A] {n : ℕ}

def Sensor (n : ℕ) (φ : G → A) : Prop :=
  ∀ a ∈ lowerCentralSeries G n, ∀ b ∈ lowerCentralSeries G n, φ (a*b) = φ a + φ b

variable {φ : G → A}

def Sensor.hom (hs : Sensor n φ) : lowerCentralSeries G n →* Multiplicative A :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (φ a))
    (fun a b => congrArg Multiplicative.ofAdd (hs a a.property b b.property))

lemma Sensor.one (hs : Sensor n φ) : φ 1 = 0 :=
  congrArg Multiplicative.toAdd (map_one hs.hom)

lemma Sensor.power (hs : Sensor n φ) (z : ℤ) {a : G} (ha : a ∈ lowerCentralSeries G n) :
    φ (a^z) = z • φ a :=
  congrArg Multiplicative.toAdd (map_zpow hs.hom ⟨a,ha⟩ z)

lemma Sensor.cons (hs : Sensor n φ) (σ : Equiv.Perm (Fin (n+1))) (z : ℤ) (r : Recipe n)
    (x : Fin (n+1) → G) :
    φ (word ((σ,z)::r) x) = z • φ (nest n (x ∘ σ)) + φ (word r x) := by
  rw [word,hs _ ((lowerCentralSeries G n).zpow_mem (nest_mem n _) z) _ (word_mem _ _),
    hs.power _ (nest_mem n _)]

lemma Sensor.nested (hs : Sensor n φ) (h : lowerCentralSeries G (n+1) = ⊥)
    (σ : Equiv.Perm (Fin (n+1))) : Separate (fun x => φ (nest n (x ∘ σ))) := by
  intro i x y z
  have he (v : Fin (n+1) → G) :
      input i x v ∘ σ = input (σ.symm i) (x ∘ σ) (v ∘ σ) := by
    funext j;simp [input,Equiv.symm_apply_eq]
  have hm : (y*z) ∘ σ = (y ∘ σ)*(z ∘ σ) := rfl
  simp only [he,hm,nest_mul h,hs _ (nest_mem n _) _ (nest_mem n _)]

theorem Sensor.separate (hs : Sensor n φ) (h : lowerCentralSeries G (n+1) = ⊥)
    (r : Recipe n) : Separate (φ ∘ word r) := by
  induction r with
  | nil => intro i x y z;simp [word,hs.one]
  | cons p r ih =>
    rcases p with ⟨σ,z⟩
    intro i x y w
    have et := hs.nested h σ i x y w
    have er := ih i x y w
    simp only [Function.comp_apply] at er
    simp only [Function.comp_apply,hs.cons,et,er,smul_add]
    abel

end WordSpectrum
