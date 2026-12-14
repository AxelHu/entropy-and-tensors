import LayerTree.Compact

/-! Finite-index observations give a shared modulus. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion BiasCompression Filter
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]

variable {c : ι → ℝ}

theorem unrestricted (h : ∀ i, Sized (U i) (c i)) (hc : Controlled m U) :
    CompactPlan.{w} U m c := by
  let d := fun i => Nat.card (X i ⧸ U i)
  haveI : ∀ i, Finite (X i ⧸ U i) := fun i => Sized.finite (h i)
  have h₀ (i) (x : X i) : d i • x ∈ U i := (qtest _).mp card_nsmul_eq_zero'
  let n := ∏ i, d i
  have hn : 0 < n := Finset.prod_pos fun i _ => Nat.card_pos
  have h₁ (i) (x : X i) : n • x ∈ U i := by
    obtain ⟨a,e⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    unfold n;rw [e,mul_comm,mul_smul]
    exact (U i).nsmul_mem (h₀ i x) _
  let f := fun i => (multiples n (X i)).mkQ
  let V := fun i => (U i).map (f i)
  have v (i) : Sized (V i) (c i) := Sized.transfer (h i) (multiples n (X i)).mkQ_surjective
    (le_comap_map _ _)
  have e (i) : (V i).comap (f i) = U i := multiple_test _ (h₁ i)
  have cv : Controlled m V := by
    intro p hp
    obtain ⟨r,c₀,g⟩ := hc p hp
    exact ⟨r,c₀,fun i => Narrow.push (g i) (multiples n (X i)).mkQ_surjective (e i)⟩
  obtain ⟨D,du,dc,de⟩ := project.{w} v cv hn (fun i => kills_reduced (X i) n)
  refine ⟨fun i => (D i).comap (f i),fun i => (Submodule.comap_mono (du i)).trans (e i).le,
    fun i => Sized.comap (dc i) (f i),?_⟩
  intro W _ T hz a x hx
  obtain ⟨S,eq⟩ := reduces (n:=n) (kills_all d h₀ hz)
  have s : Vanishes S V := by
    intro y hy
    choose z he using fun i => (multiples n (X i)).mkQ_surjective (y i)
    rw [←show (fun i => f i (z i)) = y from funext he,eq]
    apply hz
    intro i
    rw [←e,Submodule.mem_comap]
    simpa only [f,he] using hy i
  rw [←eq]
  refine de S s a _ (fun i => ?_)
  rw [←map_nsmul]
  exact hx i

end
end LayerTree
