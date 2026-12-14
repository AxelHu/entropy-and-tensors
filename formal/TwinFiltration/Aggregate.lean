import TwinFiltration.Slices
import LayerPacking.Split

/-! Simultaneity under coprime gluing, including noncyclic targets.
The ceilings q(i) and the actual costs are local to each quotient. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
universe w v j
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  {W : Type w} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution
open LayerCriterion BiasCompression

def budget {A : Type*} [AddCommGroup A] (B : Submodule ℤ A) := vol A - vol B

lemma positive {A : Type*} [AddCommGroup A] [Finite A] (B : Submodule ℤ A) :
    0 ≤ budget B := sub_nonneg.mpr (by simpa only [vol_top] using mono (le_top (a:=B)))

def Uniform (U K : ∀ i, Submodule ℤ (X i)) : Prop :=
  ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ X W),
    Vanishes T U → ∀ (a : ℕ) x, (∀ i, a • x i ∈ K i) → a • T x = 0

def Scheme (U : ∀ i, Submodule ℤ (X i)) (u : ℕ) (q : ι → ℕ) : Prop :=
  ∃ K, (∀ i, K i ≤ U i) ∧ (∀ i, budget (K i) ≤ cost u (q i) * budget (U i)) ∧
    Uniform.{w} U K

variable {q : ι → ℕ}

lemma primary_scheme [∀ i, Finite (X i)] (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    (c : ∀ i, budget (U i) ≤ (2:ℝ)^(q i)*Real.log 2) : Scheme.{w} U u q := by
  have hg : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have h (i : ι) : cod p (U i) ≤ (2:ℝ)^q i :=
    (div_le_iff₀ (lg_pos hp)).mpr ((c i).trans (mul_le_mul_of_nonneg_left hg (by positivity)))
  choose K hK cK using fun i => channel hp (hX i) hu (U i) (h i)
  refine ⟨K,fun i => (hK i).1,?_,?_⟩
  · intro i
    have b := cK i
    rw [cod,cod,←mul_div_assoc] at b
    exact (div_le_div_iff_of_pos_right (lg_pos hp)).mp b
  intro W _ T hz a z hx
  have b := universal_layers hp hX hz hu hk hK (a:ℤ) z (fun i => by
    rw [natCast_zsmul];exact (qtest _).mpr (hx i))
  rwa [natCast_zsmul] at b

variable {a b : ℕ}

lemma on_piece (hz : Vanishes T U) (kill : ∀ i, Kills (X i) (a*b))
    {K : ∀ i, Submodule ℤ (tors (X i) a)}
    (h : Uniform.{w} (fun i => LayerPacking.inside (U i) a) K)
    (r : ℕ) (hx : ∀ i, projection (kill i) (r • x i) ∈ K i) :
    b^(Fintype.card ι) • r • T x = 0 := by
  have h₀ : Vanishes (T.compLinearMap fun i => (tors (X i) a).subtype)
      (fun i => LayerPacking.inside (U i) a) := fun y hy => hz (fun i => (y i).val) hy
  have e := h _ h₀ r (fun i => projection (kill i) (x i)) (fun i => by
    rw [← map_nsmul];exact hx i)
  change r • T (fun i => b • x i) = 0 at e
  rw [smul_comm]
  simpa only [pow_one,one_mul] using
    (show r • b^(1*Fintype.card ι) • T x = 0 by rw [←all_scale];simpa only [pow_one] using e)

end
end TwinFiltration.Tensor
