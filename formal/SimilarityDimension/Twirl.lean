import SimilarityDimension.Direction

/-! Orthogonal conjugation as a linear isometric action preserving tangent cones. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def twirl (g : Spin E) : Op E →ₗᵢ[ℝ] Op E where
  toFun X := mat g*X*mat g⁻¹
  map_add' X Y := by simp [mul_add,add_mul]
  map_smul' r X := by simp
  norm_map' X := by simp

lemma twirl_apply (g : Spin E) (X : Op E) :
    twirl g X = mat g*X*mat g⁻¹ := rfl

@[fun_prop] lemma twirl_cont (X : Op E) : Continuous (fun g : Spin E => twirl g X) := by
  simp only [twirl_apply]
  fun_prop

@[simp] lemma invmat_mat (g : Spin E) : mat g⁻¹*mat g = 1 := by
  rw [←mat_mul,inv_mul_cancel,mat_one]

@[simp] lemma mat_invmat (g : Spin E) : mat g*mat g⁻¹ = 1 := by
  rw [←mat_mul,mul_inv_cancel,mat_one]

@[simp] lemma mat_inv_apply (g : Spin E) (z : E) : g⁻¹ (g z) = z := g.symm_apply_apply z
@[simp] lemma mat_apply_inv (g : Spin E) (z : E) : g (g⁻¹ z) = z := g.apply_symm_apply z

lemma twirl_mul (g u : Spin E) (X : Op E) :
    twirl (g*u) X = twirl g (twirl u X) := by
  simp only [twirl_apply,mat_mul,mul_inv_rev,mul_assoc]

@[simp] lemma twirl_one (X : Op E) : twirl (1:Spin E) X = X := by simp [twirl_apply]
@[simp] lemma twirl_unit (g : Spin E) : twirl g 1 = 1 := by simp [twirl_apply]

lemma twirl_fixed (g : Spin E) (X : Op E) : twirl g X = X ↔ mat g*X = X*mat g := by
  rw [twirl_apply]
  constructor
  · intro h
    simpa only [mul_assoc (mat g * X),invmat_mat,mul_one] using congrArg (· * mat g) h
  intro h
  rw [h,mul_assoc,mat_invmat,mul_one]

lemma twirl_depart (g u : Spin E) :
    twirl g (depart u) = depart (g*u*g⁻¹) := by
  rw [depart,depart,map_sub,twirl_unit,twirl_apply,mat_mul,mat_mul]

lemma Jet.twirl {K : Subgroup (Spin E)} {X : Op E} (h : Jet K X)
    {g : Spin E} (hg : g ∈ K) : Jet K (twirl g X) := by
  intro ε he
  obtain ⟨u,t,hu,ht,hl,ha⟩ := h ε he
  refine ⟨g*u*g⁻¹,t,K.mul_mem (K.mul_mem hg hu) (K.inv_mem hg),ht,hl,?_⟩
  rw [←twirl_depart,←map_smul,←map_sub,LinearIsometry.norm_map]
  exact ha

end SimilarityDimension
