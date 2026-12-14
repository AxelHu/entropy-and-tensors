import LocalDecoder.Finite
import TwinFiltration.Fragments

/-! Finite-index control on a set of arbitrary abelian groups killed by
a common integer, with one label reused at every incidence. -/
namespace LocalDecoder.Policy
open LayerPacking Submodule Function
open TwinFiltration TwinFiltration.Tensor
open SlidingPencil MixedSubstitution
open LayerCriterion BiasCompression
noncomputable section
universe w j v z
variable {S : Type z} {X : S → Type v} [∀ i, AddCommGroup (X i)]
  {p u n : ℕ} {U : ∀ i, Submodule ℤ (X i)}
  {q : S → ℕ} {c : S → ℝ}
open Filter

def Limited (U : ∀ i, Submodule ℤ (X i)) (u : ℕ) (q : S → ℕ) (c : S → ℝ) : Prop :=
  ∃ K, (∀ i, K i ≤ U i) ∧ (∀ i, Sized (K i) (cost u (q i)*c i)) ∧ Works.{w,j} U K u

lemma joint_piece (hu : 0 < u)
    (h : ∀ i, Sized (U i) (c i)) (hc : ∀ i, c i ≤ (2:ℝ)^(q i)*Real.log 2)
    (G : ∀ i, Submodule ℤ (X i)) [∀ i, Finite (G i)]
    (hn : 0 < n) (hX : ∀ i, Kills (X i) n) :
    Limited.{w,j} (fun i => (U i).comap (G i).subtype) u q c := by
  have b (i) := Sized.budget_le (U:=(U i).comap (G i).subtype) (c:=c i) (Sized.comap (h i) _)
  have e (i) : Kills (G i) n := fun x => Subtype.ext (hX i x.val)
  obtain ⟨D,du,dc,de⟩ := simultaneous.{w,j} hu n hn e (fun i => (b i).trans (hc i))
  exact ⟨D,du,fun i => Sized.of_budget ((dc i).trans
    (mul_le_mul_of_nonneg_left (b i) (by unfold cost;positivity))),de⟩

theorem limited (hu : 0 < u)
    (h : ∀ i, Sized (U i) (c i)) (hc : ∀ i, c i ≤ (2:ℝ)^(q i)*Real.log 2)
    (hn : 0 < n) (hX : ∀ i, Kills (X i) n) : Limited.{w,j} U u q c := by
  classical
  let A := ∀ i, Finset (X i)
  let G := fun (s : A) i => span ℤ (s i : Set (X i))
  haveI : ∀ s i, Finite (G s i) := fun s i => small (s i) hn (hX i)
  let F := Ultrafilter.of (atTop : Filter A)
  have large (i) (x : X i) : ∀ᶠ s in (F : Filter A), x ∈ G s i := by
    let s₀ : A := update (fun _ => ∅) i {x}
    refine ((eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)).mono ?_
    exact fun s hs => subset_span (show x ∈ s i from (hs i) (by simp [s₀]))
  choose D DU DC DE using fun s => joint_piece.{w} hu h hc (G s) hn hX
  let K := fun i => limit F (fun s => D s i)
  refine ⟨K,fun i => limit_le F _ (fun s => DU s i),
    fun i => limit_sized F _ (large i) (fun s => DC s i),?_⟩
  intro ι _ f hk W _ T hT a y hy
  have l : ∀ᶠ s in (F : Filter A), ∀ i, y i ∈ G s (f i) := eventually_all.mpr (fun i => large (f i) _)
  have g : ∀ᶠ s in (F : Filter A), ∀ i, a • y i ∈ localPart (G s (f i)) (D s (f i)) :=
    eventually_all.mpr hy
  obtain ⟨s,ls,gs⟩ := (l.and g).exists
  have h₀ : Vanishes (T.compLinearMap fun i => (G s (f i)).subtype)
      (fun i => (U (f i)).comap (G s (f i)).subtype) := fun z hz => hT (fun i => (z i).val) hz
  exact DE s f hk _ h₀ a (fun i => ⟨y i,ls i⟩) (fun i => (local_iff _).mp (gs i))

end
end LocalDecoder.Policy
