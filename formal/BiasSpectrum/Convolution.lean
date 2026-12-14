import BiasSpectrum.Operations
import Mathlib.Analysis.SpecificLimits.Basic

/-! A single family of surjective atoms suffices to approach the
independent law by convolution powers. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

variable {X : κ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
  {H : Slot κ → Type} [∀ t, AddCommGroup (H t)] [∀ t, Fintype (H t)]

omit [Fintype κ] [∀ i, Fintype (X i)] in
lemma Atom.add {s : Slot κ} {f g : (∀ i, X i) → A} (hf : Atom s f) (hg : Atom s g) :
    Atom s (fun x => f x + g x) := by
  constructor
  · intro i hi x y z
    simp only [hf.1 i hi x y z,hg.1 i hi x y z];abel
  · intro i hi x y
    simp only [hf.2 i hi x y,hg.2 i hi x y]

lemma Atom.strict {s : Slot κ} {f : (∀ i, X i) → A}
    (hf : Atom s f) (hs : Function.Surjective f) {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) :
    bias ψ f < 1 := by
  obtain ⟨i,hi⟩ := s.property
  let h := hf.1 i hi
  have hc : (Finset.univ.filter fun x => fiber h ψ x = 0).card < Fintype.card (∀ i, X i) := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro he
    apply hψ
    ext a
    obtain ⟨x,rfl⟩ := hs a
    have hv := (Finset.mem_filter.mp (he (Finset.mem_univ x))).2
    have e : input i x x = x := by funext j;simp [input]
    simpa only [fiber_apply,e] using DFunLike.congr_fun hv x
  rw [bias,mean_fiber (input_switch i) h ψ,Fintype.expect_eq_sum_div_card]
  simp only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,norm_div,Complex.norm_natCast]
  exact div_lt_one (by positivity) |>.mpr (by exact_mod_cast hc)

def jointLaws (H : Slot κ → Type) [∀ t, AddCommGroup (H t)] : Set (Law (∀ t, H t)) :=
  {μ | ∃ (X : κ → Alphabet) (F : ∀ t, (∀ i, (X i).obj) → H t),
    Realizes F ∧ law (assemble F) = μ}

omit [∀ t, Fintype (H t)] in
lemma joint_mem {F : ∀ t, (∀ i, X i) → H t} (hf : Realizes F) :
    law (assemble F) ∈ jointLaws H :=
  ⟨fun i => {obj:=X i},F,hf,rfl⟩

omit [∀ t, Fintype (H t)] in
lemma joint_mul {μ ν : Law (∀ t, H t)} (hμ : μ ∈ jointLaws H) (hν : ν ∈ jointLaws H) :
    μ*ν ∈ jointLaws H := by
  obtain ⟨X,f,hf,rfl⟩ := hμ
  obtain ⟨Y,g,hg,rfl⟩ := hν
  let Z := fun i => (X i).obj × (Y i).obj
  let l : ∀ i, Z i →+ (X i).obj := fun _ => AddMonoidHom.fst _ _
  let r : ∀ i, Z i →+ (Y i).obj := fun _ => AddMonoidHom.snd _ _
  let F := fun t x => f t (push l x) + g t (push r x)
  have h : Realizes F := fun t => ((hf t).pull l).add ((hg t).pull r)
  let e : (∀ i, Z i) ≃ (∀ i, (X i).obj) × (∀ i, (Y i).obj) :=
    ⟨fun x => (push l x,push r x),fun y i => (y.1 i,y.2 i),fun _ => rfl,fun _ => rfl⟩
  rw [← law_product, ←law_equiv e (assemble F) _ (fun _ => rfl)]
  exact joint_mem h

lemma joint_limit {F : ∀ t, (∀ i, X i) → H t} (hf : Realizes F)
    (hs : ∀ t, Function.Surjective (F t)) :
    independent ∈ closure (jointLaws H) := by
  let μ := law (assemble F)
  have hm : ∀ n : ℕ, μ^(n+1) ∈ jointLaws H := by
    intro n;induction n with
    | zero => rw [zero_add,pow_one];exact joint_mem hf
    | succ n ih => rw [pow_succ];exact joint_mul ih (joint_mem hf)
  have ht : Tendsto (fun n : ℕ => μ^n) atTop (𝓝 independent) := by
    apply tendsto_pi_nhds.mpr
    intro χ
    by_cases h : χ = 0
    · simp [h,μ,law_zero,independent_apply]
    obtain ⟨s,ψ,hψ,hb⟩ := joint hf h
    simp only [Pi.pow_apply,independent_apply,if_neg h]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hb.trans_lt ((hf s).strict (hs s) hψ))
  exact isClosed_closure.mem_of_tendsto (ht.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun n => subset_closure (hm n))

#print axioms joint_limit

end
end BiasSpectrum
