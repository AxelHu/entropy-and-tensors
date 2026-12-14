import TwinFiltration.Fragments

/-! An arbitrary zero box of finite index annihilates the tensor
at the product of the indices. Pass to bounded exponent in every slot. -/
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

variable {Y : ι → Type*} [∀ i, AddCommGroup (Y i)]

omit [Fintype ι] in
lemma factor (f : ∀ i, X i →ₗ[ℤ] Y i) (h : ∀ i, Surjective (f i))
    (e : ∀ x y, (∀ i, f i (x i) = f i (y i)) → T x = T y) :
    ∃ S : MultilinearMap ℤ Y W, ∀ x, S (fun i => f i (x i)) = T x := by
  classical
  choose g hg using fun i y => h i y
  let F := fun y : ∀ i, Y i => T (fun i => g i (y i))
  have r (y : ∀ i, Y i) (i : ι) (x : X i) :
      F (update y i (f i x)) = T (update (fun j => g j (y j)) i x) := by
    apply e
    intro j
    by_cases he : j = i
    · subst j;simpa using hg i (f i x)
    simp only [update_of_ne he]
  refine ⟨MultilinearMap.mk' F ?_ ?_,fun x => e _ _ (fun i => hg _ _)⟩
  · intro y i a b
    obtain ⟨a,rfl⟩ := h i a
    obtain ⟨b,rfl⟩ := h i b
    rw [←map_add,r,r,r,T.map_update_add]
  intro y i a b
  obtain ⟨b,rfl⟩ := h i b
  rw [←map_smul,r,r,T.map_update_smul]

def multiples (n : ℕ) (A : Type*) [AddCommGroup A] :=
  LinearMap.range (n • LinearMap.id : A →ₗ[ℤ] A)

lemma reduces (hT : ∀ y, n • T y = 0) :
    ∃ S : MultilinearMap ℤ (fun i => X i ⧸ multiples n (X i)) W,
      ∀ x, S (fun i => (multiples n (X i)).mkQ (x i)) = T x := by
  classical
  refine factor (fun i => (multiples n (X i)).mkQ) (fun i => (multiples n (X i)).mkQ_surjective) ?_
  intro x y h
  refine unchanged (P:=fun i z => (multiples n (X i)).mkQ z = (multiples n (X i)).mkQ (y i))
    (f:=T) h (fun _ => rfl) ?_
  intro z hz i a ha
  have b := (Submodule.Quotient.eq (multiples n (X i))).mp ((hz i).trans ha.symm)
  obtain ⟨v,hv⟩ := b
  change n • v = z i - a at hv
  have s := T.map_update_sub z i (z i) a
  rw [update_eq_self,←hv,coord,hT] at s
  exact sub_eq_zero.mp s.symm

lemma kills_all (d : ι → ℕ) (h : ∀ i, ∀ x : X i, d i • x ∈ U i) (hz : Vanishes T U)
    (x : ∀ i, X i) : (∏ i, d i) • T x = 0 := by
  have e := T.map_smul_univ (fun i => (d i:ℤ)) x
  rw [←Nat.cast_prod,natCast_zsmul] at e
  rw [←e]
  exact hz _ (fun i => by rw [natCast_zsmul];exact h _ _)

lemma kills_reduced (X : Type*) [AddCommGroup X] (n : ℕ) :
    Kills (X ⧸ multiples n X) n := by
  intro y
  obtain ⟨x,rfl⟩ := (multiples n X).mkQ_surjective y
  exact (qtest _).mpr ⟨x,rfl⟩

end
end TwinFiltration.Tensor
