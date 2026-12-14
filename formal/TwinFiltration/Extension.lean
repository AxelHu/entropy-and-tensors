import TwinFiltration.Reduction

/-! Remove the exponent hypothesis by using the product of the
initial indices as one modulus. -/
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
open Filter
variable {q : ι → ℕ} {c : ι → ℝ}

lemma multiple_test {A : Type*} [AddCommGroup A] (U : Submodule ℤ A)
    (hn : ∀ x : A, n • x ∈ U) :
    (U.map (multiples n A).mkQ).comap (multiples n A).mkQ = U := by
  apply le_antisymm _ (le_comap_map _ _)
  rintro x ⟨y,hy,e⟩
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq (multiples n A)).mp e
  change n • z = y-x at hz
  simpa only [hz,sub_sub_cancel] using U.sub_mem hy (hn z)

theorem extend (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    (h : ∀ i, Sized (U i) (c i)) (hc : ∀ i, c i ≤ (2:ℝ)^(q i)*Real.log 2) :
    Refines.{w} U u q c := by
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
  obtain ⟨D,du,dc,de⟩ := bounded.{w} hu hk v hc hn (fun i => kills_reduced (X i) n)
  have e (i) : (V i).comap (f i) = U i := multiple_test _ (h₁ i)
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

#print axioms extend

end
end TwinFiltration.Tensor
