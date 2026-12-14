import LayerTree.Finite

/-! Common tests on bounded exponent groups via finite fragments. -/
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

def CompactPlan (U : ∀ i, Submodule ℤ (X i)) (m : ℕ) (c : ι → ℝ) : Prop :=
  ∃ K, (∀ i, K i ≤ U i) ∧ (∀ i, Sized (K i) ((1+tri m)*c i)) ∧ Uniform.{w} U K

lemma piece (h : ∀ i, Sized (U i) (c i)) (hc : Controlled m U)
    (G : ∀ i, Submodule ℤ (X i)) [∀ i, Finite (G i)]
    (hn : 0 < n) (hX : ∀ i, Kills (X i) n) :
    CompactPlan.{w} (fun i => (U i).comap (G i).subtype) m c := by
  have b (i) := Sized.budget_le (U:=(U i).comap (G i).subtype) (c:=c i) (Sized.comap (h i) _)
  have e (i) : Kills (G i) n := fun x => Subtype.ext (hX i x.val)
  obtain ⟨D,du,dc,de⟩ := finite.{w} (m:=m) n hn e (hc.pull (fun i => (G i).subtype))
  exact ⟨D,du,fun i => Sized.of_budget ((dc i).trans
    (mul_le_mul_of_nonneg_left (b i) (factor_pos m))),de⟩

theorem project (h : ∀ i, Sized (U i) (c i)) (hc : Controlled m U)
    (hn : 0 < n) (hX : ∀ i, Kills (X i) n) : CompactPlan.{w} U m c := by
  classical
  let S := ∀ i, Finset (X i)
  let G := fun (s : S) i => span ℤ (s i : Set (X i))
  haveI : ∀ s i, Finite (G s i) := fun s i => small (s i) hn (hX i)
  let F := Ultrafilter.of (atTop : Filter S)
  have large (i) (x : X i) : ∀ᶠ s in (F : Filter S), x ∈ G s i := by
    let s₀ : S := update (fun _ => ∅) i {x}
    refine ((eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)).mono ?_
    exact fun s hs => subset_span (show x ∈ s i from (hs i) (by simp [s₀]))
  choose D DU DC DE using fun s => piece.{w} h hc (G s) hn hX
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

end
end LayerTree
