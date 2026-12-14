import NetworkKernels.Counting

/-!
# Elementary layers inside a finite p-group

The layers are genuine subgroups of the original group. They need
not be distinct or complementary.
-/

namespace NetworkKernels
open Subgroup
variable {G : Type*} [Group G] {p : ℕ}

structure Cover {ι : Type} [Fintype ι] (A : ι → Subgroup G) : Prop where
  size : (∏ i, Nat.card (A i)) = Nat.card G
  large : ∀ N : Subgroup G, N.Normal →
    Nat.card N ∣ ∏ i, Nat.card (N.subgroupOf (A i))

private lemma top_cover : Cover (fun _ : Unit => (⊤ : Subgroup G)) := by
  constructor
  · simp
  intro N _
  simp [card_within]

def join {ι κ : Type} (B D : Subgroup G) (A : ι → Subgroup B) (C : κ → Subgroup D) :
    ι ⊕ κ → Subgroup G := Sum.elim (fun i => lift B (A i)) (fun j => lift D (C j))

lemma prod_restrict (N B : Subgroup G) {ι : Type} [Fintype ι] (A : ι → Subgroup B) :
    (∏ i, Nat.card (N.subgroupOf (lift B (A i)))) =
    ∏ i, Nat.card ((N.subgroupOf B).subgroupOf (A i)) :=
  Finset.prod_congr rfl (fun i _ => card_restrict N B (A i))

lemma Cover.combine {ι κ : Type} [Fintype ι] [Fintype κ] {f : G →* G} (hf : Peel f)
    {A : ι → Subgroup f.range} {C : κ → Subgroup f.ker}
    (ha : Cover A) (hc : Cover C) : Cover (join f.range f.ker A C) := by
  constructor
  · rw [Fintype.prod_sum_type]
    simp only [join, Sum.elim_inl, Sum.elim_inr, card_lift, ha.size, hc.size]
    exact (card_ker_range f).symm
  intro N hN
  rw [Fintype.prod_sum_type]
  simp only [join, Sum.elim_inl, Sum.elim_inr]
  exact dvd_trans (hf.normal_dvd N hN) (Nat.mul_dvd_mul
    (dvd_trans (ha.large _ (hN.subgroupOf _)) (dvd_of_eq (prod_restrict N _ A).symm))
    (dvd_trans (hc.large _ (hN.subgroupOf _)) (dvd_of_eq (prod_restrict N _ C).symm)))

theorem primary {G : Type*} [Group G] [Fact p.Prime] [Finite G] (hg : IsPGroup p G) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Subgroup G),
      (∀ i, Elementary p (A i)) ∧ Cover A := by
  classical
  by_cases h : Elementary p G
  · refine ⟨Unit, inferInstance, fun _ => ⊤, ?_, top_cover⟩
    exact fun _ => ⟨fun x y => Subtype.ext (h.1 x y), fun x => Subtype.ext (h.2 x)⟩
  obtain ⟨f,hf⟩ := peel hg h
  obtain ⟨ι,fi,A,he,ha⟩ := primary (G := f.range) (hg.to_subgroup f.range)
  obtain ⟨κ,fj,C,he',hc⟩ := primary (G := f.ker) (hg.to_subgroup f.ker)
  refine ⟨ι ⊕ κ, inferInstance, join f.range f.ker A C, ?_, ha.combine hf hc⟩
  rintro (i|j)
  · exact (he i).lift f.range _
  · exact (he' j).lift f.ker _
termination_by Nat.card G
decreasing_by
  · exact hf.smaller.1
  · exact hf.smaller.2

end NetworkKernels
