import SparseMarkers.Cubic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Real.Sqrt

/-! Invertibility, analyticity and global metric bounds in the plane. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

lemma components (x y : E) :
    |x.1-y.1| ≤ dist x y ∧ |x.2-y.2| ≤ dist x y := by
  simp only [Prod.dist_eq,Real.dist_eq]
  exact ⟨le_max_left _ _,le_max_right _ _⟩

lemma bound {x y : E} {a : ℝ} :
    dist x y ≤ a ↔
    (-a ≤ x.1-y.1 ∧ x.1-y.1 ≤ a) ∧ (-a ≤ x.2-y.2 ∧ x.2-y.2 ≤ a) := by
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]

lemma Qlip (x y : E) : |Q x - Q y| ≤ 3 * dist x y := by
  have ⟨a,b⟩ := components x y
  have c := φ_lip (x.1-ξ 0) (y.1-ξ 0)
  rw [sub_sub_sub_cancel_right] at c
  rw [abs_le] at b c
  rw [abs_le]
  unfold Q
  constructor <;> linarith

lemma A_contract (i : ℝ) (x y : E) : dist (A i x) (A i y) ≤ dist x y / 8 := by
  have b := bound.mp (le_refl (dist x y))
  rw [bound]
  dsimp [A,r]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma B_contract (c : ℝ) (x y : E) : dist (B c x) (B c y) ≤ dist x y / 8 := by
  have b := bound.mp (le_refl (dist x y))
  have e := abs_le.mp (Qlip x y)
  rw [bound]
  dsimp [B,γ,r]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma A_reverse (i : ℝ) (x y : E) : dist x y ≤ 2^60 * dist (A i x) (A i y) := by
  have b := bound.mp (le_refl (dist (A i x) (A i y)))
  rw [bound]
  dsimp [A,r] at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma B_reverse (c : ℝ) (x y : E) : dist x y ≤ 2^60 * dist (B c x) (B c y) := by
  have b := bound.mp (le_refl (dist (B c x) (B c y)))
  have h1 : |x.1-y.1| ≤ 2^40 * dist (B c x) (B c y) := by
    rw [abs_le]
    dsimp [B,γ,r] at *
    constructor <;> linarith
  have e := φ_lip (x.1-ξ 0) (y.1-ξ 0)
  rw [sub_sub_sub_cancel_right,abs_le] at e
  rw [bound]
  dsimp [B,γ,r,Q] at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

def maps : Set (E → E) := {A 0,A 1,G,H}

lemma contracts {f : E → E} (hf : f ∈ maps) (x y : E) :
    dist (f x) (f y) ≤ dist x y / 8 := by
  simp only [maps,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact A_contract _ _ _
  · exact A_contract _ _ _
  · exact B_contract _ _ _
  · exact B_contract _ _ _

lemma maps_cont {f : E → E} (hf : f ∈ maps) : Continuous f := by
  suffices LipschitzWith 1 f from this.continuous
  exact LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one,one_mul]
    linarith [contracts hf x y,dist_nonneg (x:=x) (y:=y)]

lemma controls (x : E) :
    AnalyticAt ℝ (fun z : E => z.1) x ∧ AnalyticAt ℝ (fun z : E => z.2) x :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _,(ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _⟩

lemma A_analytic (i : ℝ) (x : E) : AnalyticAt ℝ (A i) x := by
  have ⟨u,z⟩ := controls x
  exact ((analyticAt_const (v:=r) |>.mul u).add (analyticAt_const (v:=(1-r)*i))).prod
    (analyticAt_const (v:=r^6) |>.mul z)

lemma B_analytic (c : ℝ) (x : E) : AnalyticAt ℝ (B c) x := by
  have ⟨u,z⟩ := controls x
  have b := u.sub (analyticAt_const (v:=ξ 0))
  have he : AnalyticAt ℝ Q x :=
    ((b.pow 3).div ((analyticAt_const (v:=(1:ℝ))).add (b.pow 2))
      (show (1:ℝ)+(x.1-ξ 0)^2 ≠ 0 by positivity)).add z
  have e := analyticAt_const (v:=γ) (x:=x) (𝕜:=ℝ)
  exact (analyticAt_const (v:=c) |>.sub (e.mul he)).prod
    (analyticAt_const (v:=d) |>.add (e.mul b))

lemma A_onto (i : ℝ) : Function.Surjective (A i) := by
  rintro ⟨x,y⟩
  refine ⟨((x-(1-r)*i)/r,y/r^6),?_⟩
  apply Prod.ext <;> dsimp [A,r] <;> ring

lemma B_onto (c : ℝ) : Function.Surjective (B c) := by
  rintro ⟨x,y⟩
  let u := (y-d)/γ+ξ 0
  refine ⟨(u,(c-x)/γ-φ (u-ξ 0)),?_⟩
  apply Prod.ext <;> dsimp [B,Q,u,γ,r] <;> ring



def eu (x y : E) : ℝ := Real.sqrt ((x.1-y.1)^2+(x.2-y.2)^2)

lemma eu_compare (x y : E) : dist x y ≤ eu x y ∧ eu x y ≤ 2*dist x y := by
  have hs : 0 ≤ eu x y := Real.sqrt_nonneg _
  have he : eu x y ^ 2 = (x.1-y.1)^2+(x.2-y.2)^2 := Real.sq_sqrt (by positivity)
  have h1 := sq_le_sq.mpr ((components x y).1.trans (le_abs_self (dist x y)))
  have h2 := sq_le_sq.mpr ((components x y).2.trans (le_abs_self (dist x y)))
  constructor
  · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    constructor <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  · nlinarith [dist_nonneg (x:=x) (y:=y)]

lemma eu_bounds (f : E → E) (h1 : ∀ a b, dist (f a) (f b) ≤ dist a b / 8)
    (h2 : ∀ a b, dist a b ≤ 2^60*dist (f a) (f b)) (x y : E) :
    eu x y ≤ 2^61 * eu (f x) (f y) ∧ eu (f x) (f y) ≤ eu x y / 4 := by
  constructor <;> linarith [eu_compare x y,eu_compare (f x) (f y),h1 x y,h2 x y]


theorem global_bounds (f : E → E) (hf : f ∈ maps) :
    Function.Surjective f ∧ (∀ x, AnalyticAt ℝ f x) ∧
      ∀ x y, eu x y ≤ 2^61 * eu (f x) (f y) ∧ eu (f x) (f y) ≤ eu x y / 4 := by
  have hc := eu_bounds f (contracts hf)
  simp only [maps,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨A_onto _,A_analytic _,hc (A_reverse _)⟩
  · exact ⟨A_onto _,A_analytic _,hc (A_reverse _)⟩
  · exact ⟨B_onto _,B_analytic _,hc (B_reverse _)⟩
  · exact ⟨B_onto _,B_analytic _,hc (B_reverse _)⟩
end

end SparseMarkers
