import PlaneDiameter.Compact

/-! Enclosure and the equality alternative for arbitrary nonempty sets. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma fit {X : Set ℂ} (hn : X.Nonempty) (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) :
    ∃ (c : ℂ) (d : ℝ) (θ : ℝ) (k : Param), θ∈Set.Icc (0:ℝ) π ∧ Triangle k ∧
    ∀ x∈X, aligned c d x ∈ body k θ := by
  classical
  obtain ⟨o,ho⟩ := hn
  let y := fun x : X => fitting x.1
  have hstep (u : Finset X) : (model o ∩ ⋂ i ∈ u, y i).Nonempty := by
    let a : X := ⟨o,ho⟩
    let v := insert a u
    let b : v := ⟨a, Finset.mem_insert_self _ _⟩
    let f := fun i : v => i.val.val
    obtain ⟨p,hp,hs⟩ := bundle_fit (x:=f) b (fun i j =>
      h _ i.val.property _ j.val.property)
    refine ⟨p,hp,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
    exact hs ⟨i,Finset.mem_insert_of_mem hi⟩
  obtain ⟨⟨c,d,θ,r,k⟩,hp,hs⟩ := (fitting_compact o).inter_iInter_nonempty y
    (fun i => fitting_closed i.val) hstep
  exact ⟨c,d,θ,k,hp.2.2.1,hp.2.2.2.2,fun x hx =>
    observe hp (Set.mem_iInter.mp hs (⟨x,hx⟩ : X))⟩

lemma jung_plane {X : Set ℂ} (hn : X.Nonempty) (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) :
    ∃ c : ℂ, ∀ z∈X, dist c z ≤ 1/Real.sqrt 3 := by
  obtain ⟨c,d,θ,k,hθ,_,hh⟩ := fit hn h
  refine ⟨c,fun x hx => ?_⟩
  rw [← aligned_norm c d]
  exact (hh x hx).1.trans (radius_circle hθ)

theorem equality {X : Set ℂ} (ht : Tests) (hn : X.Nonempty)
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (he : price X = price reuleaux) :
    ∃ (c : ℂ) (d : ℝ), ∀ x∈X, aligned c d x ∈ reuleaux := by
  obtain ⟨c,d,θ,k,hθ,_,hh⟩ := fit hn h
  have hrad (x : ℂ) (hx : x∈X) : dist c x ≤ radius (beta θ) := by
    rw [← aligned_norm c d]
    exact (hh x hx).1
  have hq := supremum_le hn (global_angle ht reference h hrad)
  rw [radius_back hθ] at hq
  have hz : θ=0 := by linarith [hθ.1]
  subst θ
  refine ⟨c,d,fun x hx j => ?_⟩
  have hs := (hh x hx).2 j
  simpa only [opposite,angle,mul_zero,add_zero,radial,beta,sub_zero,radius_circ,
    Complex.real_smul,vertex,spoke] using hs
