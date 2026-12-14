import LayerTree.Product

/-! A common label survives passage to bounded-exponent groups of arbitrary size. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion BiasCompression Filter
noncomputable section
universe w j v
variable {A : Type v} [AddCommGroup A] {p n k : ℕ} {H : Submodule ℤ A}

variable {c : ℝ}

def RepeatedPlan (H : Submodule ℤ A) (k : ℕ) (c : ℝ) : Prop :=
  ∃ D ≤ H, Sized D ((1+tri k)*c) ∧ Repeats.{w,j} H D k

lemma common_piece (h : Sized H c) (m : Slim H)
    (G : Submodule ℤ A) [Finite G] (hn : 0 < n) (hX : Kills A n) :
    RepeatedPlan.{w,j} (H.comap G.subtype) k c := by
  have b := Sized.budget_le (U:=H.comap G.subtype) (c:=c) (Sized.comap h _)
  have e : Kills G n := fun x => Subtype.ext (hX x.val)
  obtain ⟨D,du,dc,de⟩ := common_finite.{w,j} (k:=k) n hn e (m.pull G.subtype)
  exact ⟨D,du,Sized.of_budget (dc.trans
    (mul_le_mul_of_nonneg_left b (factor_pos k))),de⟩

theorem common_project (h : Sized H c) (m : Slim H)
    (hn : 0 < n) (hX : Kills A n) : RepeatedPlan.{w,j} H k c := by
  classical
  let G := fun (s : Finset A) => span ℤ (s : Set A)
  haveI : ∀ s, Finite (G s) := fun s => small s hn hX
  let F := Ultrafilter.of (atTop : Filter (Finset A))
  have large (x : A) : ∀ᶠ s in (F : Filter (Finset A)), x ∈ G s := by
    refine ((eventually_ge_atTop ({x} : Finset A)).filter_mono (Ultrafilter.of_le _)).mono ?_
    exact fun s hs => subset_span (show x ∈ s from hs (by simp))
  choose D DU DC DE using fun s => common_piece.{w,j} (k:=k) h m (G s) hn hX
  let K := limit F D
  refine ⟨K,limit_le F _ DU,limit_sized F _ large DC,?_⟩
  intro ι _ l W _ T hT a y hy
  have g : ∀ᶠ s in (F : Filter (Finset A)), ∀ i, a • y i ∈ localPart (G s) (D s) :=
    eventually_all.mpr hy
  have f : ∀ᶠ s in (F : Filter (Finset A)), ∀ i, y i ∈ G s :=
    eventually_all.mpr (fun i => large _)
  obtain ⟨s,ls,gs⟩ := (f.and g).exists
  have h₀ : Vanishes (T.compLinearMap fun _ => (G s).subtype)
      (fun _ => H.comap (G s).subtype) := fun z hz => hT (fun i => (z i).val) hz
  exact DE s l _ h₀ a (fun i => ⟨y i,ls i⟩) (fun i => (local_iff _).mp (gs i))

end
end LayerTree
