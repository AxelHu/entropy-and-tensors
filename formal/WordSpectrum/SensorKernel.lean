import WordSpectrum.Sensor

/-! A central quotient makes a sensor into an actual identity test; a faithful one reads the whole layer. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {G A : Type} [Group G] [AddCommGroup A] {n : ℕ} {φ : G → A}

def Sensor.blind (hs : Sensor n φ) : Subgroup G :=
  hs.hom.ker.map (lowerCentralSeries G n).subtype

lemma Sensor.blind_iff (hs : Sensor n φ) {g : G} :
    g ∈ hs.blind ↔ g ∈ lowerCentralSeries G n ∧ φ g = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,congrArg Multiplicative.toAdd (show hs.hom x = 1 from hx)⟩
  · rintro ⟨hg,hφ⟩
    exact ⟨⟨g,hg⟩,congrArg Multiplicative.ofAdd hφ,rfl⟩

lemma Sensor.normal (hs : Sensor n φ) (h : lowerCentralSeries G (n+1) = ⊥) :
    hs.blind.Normal where
  conj_mem a ha b := by
    rw [←(central_last h (hs.blind_iff.mp ha).1 b).eq,mul_inv_cancel_right]
    exact ha

lemma faithful_sensor [Finite G] (h : lowerCentralSeries G (n+1) = ⊥) :
    ∃ (A : Alphabet) (φ : G → A.obj), Sensor n φ ∧
      ∀ g ∈ lowerCentralSeries G n, φ g = 0 ↔ g = 1 := by
  let H := lowerCentralSeries G n
  letI : CommGroup H := {
    (inferInstance : Group H) with
    mul_comm := fun a b => Subtype.ext (central_last h a.property b.val).eq }
  letI : Fintype (Additive H) := Fintype.ofFinite _
  let φ : G → Additive H := fun g => if hg : g ∈ H then Additive.ofMul ⟨g,hg⟩ else 0
  refine ⟨{obj:=Additive H},φ,?_,?_⟩
  · intro a ha b hb
    change φ (a*b) = φ a + φ b
    simp only [φ,dif_pos (H.mul_mem ha hb),dif_pos (show a ∈ H from ha),dif_pos (show b ∈ H from hb)]
    rfl
  · intro g hg
    change φ g = (0 : Additive H) ↔ g = 1
    rw [show φ g = Additive.ofMul (⟨g,hg⟩ : H) from dif_pos hg]
    change (⟨g,hg⟩ : H) = 1 ↔ g = 1
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

end WordSpectrum
