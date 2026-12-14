import BiasSpectrum.Convolution

/-! Sampling all slots at once. Every input carries one scalar and a
vector of labels. For each slot we select one incident input supplying
the label and use the other incident inputs for scalar multiplication. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]


namespace Sample
variable {H : Slot κ → Type} [∀ t, AddCommGroup (H t)] [∀ t, Fintype (H t)]
  [hm : ∀ t, Module (ZMod N) (H t)]

abbrev Payload (N : ℕ) (H : Slot κ → Type) := ZMod N × ∀ t, H t

def sample (s : Slot κ) (a : κ) (x : κ → Payload N H) : H s :=
  (∏ j ∈ s.val.erase a, (x j).1) • (x a).2 s

omit [Fintype κ] [NeZero N] [∀ t, Fintype (H t)] in
lemma sample_atom (s : Slot κ) {a : κ} (ha : a ∈ s.val) :
    Atom (X:=fun _ => Payload N H) s (sample s a) := by
  have he : ∀ (t : Finset κ) (i : κ), i ∉ t → ∀ x y : κ → Payload N H,
      (∏ j ∈ t, ((input i x y) j).1) = ∏ j ∈ t, (x j).1 := by
    intro t i hi x y
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : i ≠ j := by rintro rfl;contradiction
    simp [input,hj']
  constructor
  · intro i hi x y z
    by_cases h : i = a
    · subst i
      simp only [sample,he _ a (Finset.notMem_erase a _)]
      simp [input,smul_add]
    have hu : i ∈ s.val.erase a := Finset.mem_erase.mpr ⟨h,hi⟩
    have hh : ∀ y : κ → Payload N H, sample s a (input i x y) =
        ((y i).1 * ∏ j ∈ (s.val.erase a).erase i, (x j).1) • (x a).2 s := by
      intro v
      unfold sample
      rw [←Finset.mul_prod_erase _ _ hu,he _ i (Finset.notMem_erase i _)]
      simp [input,h]
    rw [hh,hh,hh]
    simp [add_mul,add_smul]
  · intro i hi x y
    have h : i ≠ a := by rintro rfl;contradiction
    have h' : i ∉ s.val.erase a := fun e => hi (Finset.mem_of_mem_erase e)
    rw [sample,he _ i h']
    simp [input,h,sample]

omit [Fintype κ] [NeZero N] [∀ t, Fintype (H t)] in
lemma sample_surjective (s : Slot κ) (a : κ) :
    Function.Surjective (sample (H:=H) (N:=N) s a) := by
  intro y
  refine ⟨fun _ => (1,Pi.single s y),?_⟩
  simp [sample]

include hm in
theorem independent_joint : independent ∈ closure (jointLaws H) := by
  let a := fun t : Slot κ => t.property.choose
  let F : ∀ t, (κ → Payload N H) → H t := fun t => sample t (a t)
  exact joint_limit (F:=F) (fun t => sample_atom t t.property.choose_spec)
    (fun t => sample_surjective t _)
end Sample

theorem Model.center_realizable (M : Model κ A N) : M.center ∈ laws κ A := by
  letI : ∀ t, Module (ZMod N) (M.H t).obj := fun t => AddCommGroup.zmodModule (M.H t).ann
  have h : MapsTo (transport M.P) (jointLaws (fun t => (M.H t).obj)) (genuine κ A) := by
    rintro _ ⟨X,F,hf,rfl⟩
    rw [transport_law]
    exact mem_genuine (M.linear.substitute hf)
  have he : transport M.P independent = M.center := transport_law M.P id
  rw [←he]
  exact h.closure (transport_continuous M.P) (Sample.independent_joint (N:=N))

theorem laws_iff_center [Fintype A] [Nonempty κ] (h : FieldInverse κ)
    (hk : 2 ≤ Fintype.card κ) (ann : ∀ a : A, N • a = 0) :
    laws κ A = range (Model.center (κ:=κ) (A:=A) (N:=N)) := by
  apply Subset.antisymm
  · exact fun μ hμ => (laws_represent h hk ann μ hμ).1
  · rintro _ ⟨M,rfl⟩;exact M.center_realizable

#print axioms Model.center_realizable
#print axioms laws_iff_center

end
end BiasSpectrum
