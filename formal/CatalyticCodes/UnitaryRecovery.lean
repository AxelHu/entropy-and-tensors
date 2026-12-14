import CatalyticCodes.GraphFactorClosure
import CatalyticCodes.UnitaryChanges

/-! # Unitary reconstruction once monomial product bases are known -/

open scoped BigOperators TensorProduct
namespace CatalyticCodes.UnitaryRecovery
open ClosedStar GraphCoefficients GraphIsometry GraphRigidity GraphWeights GraphFactors
open GraphSplitSystems GraphFactorRecovery GraphFactorClosure UnitaryAxes UnitaryChanges

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] [∀ i, Fintype (G.neighborSet i)]
variable {A : V → Type*} [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)] [∀ i, DecidableEq (A i)]
variable {X Y : V → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]

open Classical in
structure UnitaryConclusion (S : System G A) (U : Words X → ℂ) (W : Words Y → ℂ) where
  factors : FactorConclusion S U W
  left_unitary : ∀ i, IsUnitary (factors.firstChange i)
  right_unitary : ∀ i, IsUnitary (factors.secondChange i)

private theorem character_unit {B : Type*} [AddCommGroup B] [Finite B] (χ : AddChar B ℂ) (x : B) :
    star (χ x) * χ x = 1 := by
  change starRingEnd ℂ (χ x) * χ x = 1
  rw [← AddChar.inv_apply_eq_conj, inv_mul_cancel₀ ((AddChar.val_isUnit _ _).ne_zero)]

private theorem unit_div {a b : ℂ} (ha : star a*a = 1) (hb : star b*b = 1) :
    star (a/b)*(a/b) = 1 := by
  change starRingEnd ℂ (a/b)*(a/b) = 1
  rw [map_div₀,← mul_div_mul_comm]
  change (star a*a) / (star b*b) = 1
  rw [ha,hb,div_one]

set_option maxHeartbeats 600000 in
/-- For a monomial product identity with unit weights and normalized
factors, the resulting factor identifications can be made exactly
unitary, without assuming product-basis positivity. -/
noncomputable def recover_unitary
    (S : System G A) (girth : 5 ≤ G.egirth) (neighbor : ∀ i, ∃ j, G.Adj i j)
    (x₀ : Words X) (y₀ : Words Y) (f : ∀ i, X i × Y i ≃ A i)
    (κ : ∀ i, X i × Y i → ℂ) (hk : ∀ i x, star (κ i x) * κ i x = 1)
    (U : Words X → ℂ) (W : Words Y → ℂ)
    (hU : hdot U U = 1) (hW : hdot W W = 1)
    (eq : ∀ w : (∀ i, X i × Y i), normalized S (fun i => f i (w i)) =
      (∏ i, κ i (w i)) * (U (fun i => (w i).1) * W (fun i => (w i).2))) :
    UnitaryConclusion S U W := by
  classical
  let n := normalization A
  have hn : n ≠ 0 := normalization_ne_zero A
  let U₀ := n⁻¹ • U
  have kn i x : κ i x ≠ 0 := fun hz => by simpa [hz] using hk i x
  have raw (w : ∀ i, X i × Y i) : S.amplitude (fun i => f i (w i)) =
      (∏ i, κ i (w i)) * (U₀ (fun i => (w i).1) * W (fun i => (w i).2)) := by
    have he := eq w
    change n * S.amplitude (fun i => f i (w i)) = _ at he
    change _ = (∏ i, κ i (w i)) * ((n⁻¹ * U (fun i => (w i).1)) * W (fun i => (w i).2))
    calc
      _ = n⁻¹ * (n * S.amplitude (fun i => f i (w i))) := by simp [hn]
      _ = _ := by rw [he]; ac_rfl
  let R := recover_factors S f girth neighbor x₀ y₀ κ kn U₀ W raw
  let P := firstSub f
  let Q := secondSub f
  let S₁ := firstSystem S f R.cross
  let S₂ := secondSystem S f R.cross
  let t := R.translation
  let a (x : Words X) := S₁.amplitude (fun i => R.left i (x i))
  let b (y : Words Y) := S₂.amplitude (fun i => R.right i (y i))
  let c := n * S.amplitude t
  let d (i : V) (x : X i) (y : Y i) :=
    centreCharacter S t i ((R.left i x).val + (R.right i y).val) / κ i (x,y)
  have hd i x y : star (d i x y) * d i x y = 1 := unit_div (character_unit _ _) (hk i _)
  have nonzero (x : Words X) (y : Words Y) : U x * W y ≠ 0 := by
    intro h
    have hz : normalized S (fun i => f i (x i,y i)) = 0 := by
      simpa [h] using eq (fun i => (x i,y i))
    exact mul_ne_zero hn (S.amplitude_ne_zero _) hz
  have h₀U : U x₀ ≠ 0 := fun hz => nonzero x₀ y₀ (by simp [hz])
  have h₀W : W y₀ ≠ 0 := fun hz => nonzero x₀ y₀ (by simp [hz])
  have hprod (x : Words X) (y : Words Y) :
      U x * W y = c * a x * b y * ∏ i, d i (x i) (y i) := by
    let au (i : V) := R.left i (x i)
    let bv (i : V) := R.right i (y i)
    let w (i : V) : A i := (au i).val + (bv i).val
    have hor : (fun i => f i (x i,y i)) = t+w := by
      funext i
      change f i (x i,y i) = t i + ((au i).val + (bv i).val)
      rw [R.labels,add_assoc]
    have he := eq (fun i => (x i,y i))
    dsimp only at he
    change n * S.amplitude (fun i => f i (x i,y i)) = _ at he
    rw [hor,amplitude_translate S girth,product_amplitude S f R.cross au bv] at he
    change n * (S.amplitude t * (a x * b y) * (∏ i, centreCharacter S t i (w i))) =
      (∏ i, κ i (x i,y i)) * (U x * W y) at he
    have hkn : (∏ i, κ i (x i,y i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => kn i _)
    simp only [d,Finset.prod_div_distrib]
    rw [← mul_div_assoc,eq_div_iff hkn,mul_comm (U x * W y)]
    exact he.symm.trans (by dsimp [c]; ac_rfl)
  let c₁ := c * b y₀ / (W y₀ * normalization (fun i => P i))
  let c₂ := c * a x₀ / (U x₀ * normalization (fun i => Q i))
  have ha (x : Words X) : U x =
      c₁ * (∏ i, d i (x i) (y₀ i)) * normalized S₁ (fun i => R.left i (x i)) := by
    change _ = c₁ * (∏ i, d i (x i) (y₀ i)) * (normalization (fun i => P i) * a x)
    have hn₁ := normalization_ne_zero (fun i => P i)
    have he := hprod x y₀
    unfold c₁
    field_simp
    exact he.trans (by ac_rfl)
  have hb (y : Words Y) : W y =
      c₂ * (∏ i, d i (x₀ i) (y i)) * normalized S₂ (fun i => R.right i (y i)) := by
    change _ = c₂ * (∏ i, d i (x₀ i) (y i)) * (normalization (fun i => Q i) * b y)
    have hn₂ := normalization_ne_zero (fun i => Q i)
    have he := hprod x₀ y
    unfold c₂
    field_simp
    exact (mul_comm _ _).trans (he.trans (by ac_rfl))
  have ex₁ := exact_unitary_rescaling R.left U (normalized S₁) hU (normalized_graph_unit S₁)
    c₁ (fun i x => d i x (y₀ i)) (fun i x => hd i x _) ha
  have ex₂ := exact_unitary_rescaling R.right W (normalized S₂) hW (normalized_graph_unit S₂)
    c₂ (fun i y => d i (x₀ i) y) (fun i y => hd i _ y) hb
  let L := Classical.choose ex₁
  let H := Classical.choose ex₂
  have hl := Classical.choose_spec ex₁
  have hh := Classical.choose_spec ex₂
  exact ⟨⟨P,Q,generated_cover f,generated_disjoint S f R.cross neighbor,
    generated_orthogonality S f R.cross,S₁,S₂,firstSystem_eval S f R.cross,
    secondSystem_eval S f R.cross,L,H,hl.2,hh.2⟩,hl.1,hh.1⟩

end CatalyticCodes.UnitaryRecovery

#print axioms CatalyticCodes.UnitaryRecovery.recover_unitary
