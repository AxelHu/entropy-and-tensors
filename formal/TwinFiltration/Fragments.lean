import TwinFiltration.Limit
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-! The finite scheme extends to all bounded-exponent groups. -/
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

lemma small {A : Type*} [AddCommGroup A] (s : Finset A) {n : ℕ}
    (hn : 0 < n) (h : Kills A n) : Finite (span ℤ (s:Set A)) := by
  haveI := Module.Finite.span_of_finite ℤ s.finite_toSet
  apply Module.finite_of_fg_torsion
  intro x
  refine ⟨⟨(n:ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩,?_⟩
  change (n:ℤ) • x = 0
  rw [natCast_zsmul]
  exact Subtype.ext (h x.val)

def Refines (U : ∀ i, Submodule ℤ (X i)) (u : ℕ) (q : ι → ℕ) (c : ι → ℝ) : Prop :=
  ∃ K, (∀ i, K i ≤ U i) ∧ (∀ i, Sized (K i) (cost u (q i)*c i)) ∧ Uniform.{w} U K

lemma finite_piece (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    (h : ∀ i, Sized (U i) (c i)) (hc : ∀ i, c i ≤ (2:ℝ)^(q i)*Real.log 2)
    (G : ∀ i, Submodule ℤ (X i)) [∀ i, Finite (G i)]
    (hn : 0 < n) (hX : ∀ i, Kills (X i) n) :
    Refines.{w} (fun i => (U i).comap (G i).subtype) u q c := by
  have b (i) := Sized.budget_le (U:=(U i).comap (G i).subtype) (c:=c i) (Sized.comap (h i) _)
  have e (i) : Kills (G i) n := fun x => Subtype.ext (hX i x.val)
  obtain ⟨D,du,dc,de⟩ := split.{w} hu hk n hn e (fun i => (b i).trans (hc i))
  exact ⟨D,du,fun i => Sized.of_budget ((dc i).trans
    (mul_le_mul_of_nonneg_left (b i) (by unfold cost;positivity))),de⟩

theorem bounded (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    (h : ∀ i, Sized (U i) (c i)) (hc : ∀ i, c i ≤ (2:ℝ)^(q i)*Real.log 2)
    (hn : 0 < n) (hX : ∀ i, Kills (X i) n) : Refines.{w} U u q c := by
  classical
  let S := ∀ i, Finset (X i)
  let G := fun (s : S) i => span ℤ (s i : Set (X i))
  haveI : ∀ s i, Finite (G s i) := fun s i => small (s i) hn (hX i)
  let F := Ultrafilter.of (atTop : Filter S)
  have large (i) (x : X i) : ∀ᶠ s in (F : Filter S), x ∈ G s i := by
    let s₀ : S := update (fun _ => ∅) i {x}
    refine ((eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)).mono ?_
    exact fun s hs => subset_span (show x ∈ s i from (hs i) (by simp [s₀]))
  choose D DU DC DE using fun s => finite_piece.{w} hu hk h hc (G s) hn hX
  let K := fun i => limit F (fun s => D s i)
  refine ⟨K,fun i => limit_le F _ (fun s => DU s i),
    fun i => limit_sized F _ (large i) (fun s => DC s i),?_⟩
  intro W _ T hT a y hy
  have l : ∀ᶠ s in (F : Filter S), ∀ i, y i ∈ G s i := eventually_all.mpr (fun i => large i _)
  have g : ∀ᶠ s in (F : Filter S), ∀ i, a • y i ∈ localPart (G s i) (D s i) :=
    eventually_all.mpr hy
  obtain ⟨s,ls,gs⟩ := (l.and g).exists
  have h₀ : Vanishes (T.compLinearMap fun i => (G s i).subtype)
      (fun i => (U i).comap (G s i).subtype) := fun z hz => hT (fun i => (z i).val) hz
  exact DE s _ h₀ a (fun i => ⟨y i,ls i⟩) (fun i => (local_iff _).mp (gs i))

#print axioms bounded

end
end TwinFiltration.Tensor
