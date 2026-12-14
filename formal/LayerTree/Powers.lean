import LayerTree.Repetition

/-! One refinement for every tensor power up to the prescribed arity,
including observations on infinite abelian groups. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion BiasCompression Filter
noncomputable section
universe w j v
variable {A : Type v} [AddCommGroup A] {p n k : ℕ} {H : Submodule ℤ A}

variable {c : ℝ}

lemma repeated_plan (h : Sized H c) (m : Slim H) :
    RepeatedPlan.{w,j} H k c := by
  let d := Nat.card (A ⧸ H)
  haveI : Finite (A ⧸ H) := Sized.finite h
  have hd : 0 < d := Nat.card_pos
  have h₀ (x : A) : d • x ∈ H := (qtest _).mp card_nsmul_eq_zero'
  let n := d^(k+1)
  have hn : 0 < n := pow_pos hd _
  have h₁ (x : A) : n • x ∈ H := by
    rw [show n=d^k*d from pow_succ d k, mul_smul]
    exact H.nsmul_mem (h₀ x) _
  let f := (multiples n A).mkQ
  let V := H.map f
  have v : Sized V c := Sized.transfer h (multiples n A).mkQ_surjective (le_comap_map _ _)
  have e : V.comap f = H := multiple_test _ h₁
  have cv : Slim V := fun p hp => Narrow.push (m p hp) (multiples n A).mkQ_surjective e
  obtain ⟨D,du,dc,de⟩ := common_project.{w,j} (k:=k) v cv hn (kills_reduced A n)
  refine ⟨D.comap f,(Submodule.comap_mono du).trans e.le, Sized.comap dc f,?_⟩
  intro ι _ l W _ T hz a x hx
  have ht (y) : n • T y = 0 := by
    have g := kills_all (fun _ => d) (fun _ => h₀) hz y
    rw [Finset.prod_const, Finset.card_univ] at g
    rw [show n = d^(k+1-Fintype.card ι)*d^Fintype.card ι by
      rw [←pow_add,Nat.sub_add_cancel (by omega)], mul_smul,g,smul_zero]
  obtain ⟨S,eq⟩ := reduces ht
  have s : Vanishes S (fun _ => V) := by
    intro y hy
    choose z he using fun i => (multiples n A).mkQ_surjective (y i)
    rw [←show (fun i => f (z i)) = y from funext he,eq]
    apply hz
    intro i
    rw [←e,Submodule.mem_comap]
    simpa only [f,he] using hy i
  rw [←eq]
  refine de l S s a _ (fun i => ?_)
  rw [←map_nsmul]
  exact hx i

theorem powers (H : Submodule ℤ A) [Finite (A ⧸ H)] [IsAddCyclic (A ⧸ H)] (k : ℕ) :
    ∃ D ≤ H, Finite (A ⧸ D) ∧ vol (A ⧸ D) ≤ (1+tri k)*vol (A ⧸ H) ∧
      ∀ {ι : Type j} [Fintype ι], Fintype.card ι ≤ k →
      ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ (fun _ : ι => A) W),
        Vanishes T (fun _ => H) → T ∈ Slices W (fun _ => D.mkQ) := by
  have base : Sized H (vol (A ⧸ H)) := Sized.of_finite le_rfl
  obtain ⟨D,du,dc,e⟩ := repeated_plan.{w,j} (k:=k) base (fun _ hp => Narrow.cyclic hp H)
  letI f : Finite (A ⧸ D) := Sized.finite dc
  refine ⟨D,du,f,Sized.bound dc,?_⟩
  intro ι _ l W _ T hz
  letI : Module.Finite ℤ (A ⧸ D) := Module.Finite.of_finite
  letI : Module.FinitePresentation ℤ (A ⧸ D) := Module.finitePresentation_of_finite ℤ _
  apply (arithmetical_layer_criterion arithmetic_int _ (fun _ => D.mkQ_surjective) T).mp
  intro a x hx
  exact (absolute a _).mpr (e l T hz _ x (fun i => (qtest _).mp ((absolute a _).mp (hx i))))

#print axioms powers

end
end LayerTree
