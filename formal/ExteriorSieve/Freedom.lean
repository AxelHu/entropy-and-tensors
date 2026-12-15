import ExteriorSieve.Strips

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {s : Finset ι} {H : ι → Submodule K V}

def Indep (s : Finset ι) (P : ι → Submodule K V) : Prop :=
  ∀ (t : Finset ι), t ⊆ s → ∀ f : ι → V,
    (∀ i ∈ t, f i ∈ P i) → (∑ i ∈ t, f i) = 0 → ∀ i ∈ t, f i = 0

def hull (s : Finset ι) (P : ι → Submodule K V) := ⨆ i ∈ s, P i

abbrev Free (s : Finset ι) (H : ι → Submodule K V) (k : ℕ) :=
  Indep s (fun i => strip (H i) k)

abbrev total (s : Finset ι) (H : ι → Submodule K V) (k : ℕ) :=
  hull s (fun i => strip (H i) k)

lemma Indep.sub {t} (hs : Indep s H) (ht : t ⊆ s) : Indep t H :=
  fun u hu => hs u (hu.trans ht)

lemma Indep.mono {G} (hs : Indep s H) (hG : ∀ i, G i ≤ H i) : Indep s G :=
  fun t ht f hf => hs t ht f (fun i hi => hG i (hf i hi))

lemma part_le {i : ι} (hi : i ∈ s) : H i ≤ hull s H :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

lemma sum_le_hull {f : ι → V} (hf : ∀ i ∈ s, f i ∈ H i) :
    (∑ i ∈ s, f i) ∈ hull s H :=
  Submodule.sum_mem _ fun i hi => part_le hi (hf i hi)

lemma split_hull {x : V} (hx : x ∈ hull s H) :
    ∃ f : ι → V, (∀ i ∈ s, f i ∈ H i) ∧ ∑ i ∈ s, f i = x := by
  obtain ⟨f,hf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum H x).mp hx
  exact ⟨fun i => f i,fun i _ => (f i).2,hf⟩

lemma hull_insert (i : ι) (s : Finset ι) (P : ι → Submodule K V) :
    hull (insert i s) P = P i ⊔ hull s P := by
  exact Finset.iSup_insert i s P

lemma Indep.disjoint {i : ι} (hs : Indep (insert i s) H) (hi : i ∉ s) :
    Disjoint (H i) (hull s H) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  obtain ⟨f,hf,rfl⟩ := split_hull hy
  let g (j : ι) := if j = i then -∑ l ∈ s, f l else f j
  have eq (j : ι) (hj : j ∈ s) : g j = f j := if_neg (by
    rintro rfl;exact hi hj)
  have mem : ∀ j ∈ insert i s, g j ∈ H j := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa [g] using (H j).neg_mem hx
    · exact (eq j hj).symm ▸ hf j hj
  have z : (∑ j ∈ insert i s,g j) = 0 := by
    rw [sum_insert hi,sum_congr rfl eq]
    simp [g]
  simpa [g] using hs _ (Subset.refl _) _ mem z i (mem_insert_self i s)

lemma Indep.rank [FiniteDimensional K V] (hs : Indep s H) :
    finrank K (hull s H) = ∑ i ∈ s, finrank K (H i) := by
  induction s using Finset.induction_on with
  | empty =>
    have z : hull ∅ H = ⊥ := bot_unique (iSup_le fun i => iSup_le fun hi => False.elim (notMem_empty i hi))
    rw [z,finrank_bot,sum_empty]
  | @insert i s hi ih =>
    have e := (H i).finrank_sup_add_finrank_inf_eq (hull s H)
    rw [(hs.disjoint hi).eq_bot,finrank_bot,add_zero] at e
    rw [hull_insert,sum_insert hi,e,ih (hs.sub (subset_insert i s))]

lemma curry_sum (f : ι → Alt K V (h+1)) (s : Finset ι) (x : V) :
    (∑ i ∈ s, f i).curryLeft x = ∑ i ∈ s, (f i).curryLeft x := by
  induction s using Finset.induction_on with
  | empty => simp [AlternatingMap.curryLeft_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,AlternatingMap.curryLeft_add,LinearMap.add_apply,ih]

lemma raise (hs : Free s H h) : Free s H (h+1) := by
  intro t ht f hf z i hi
  refine AlternatingMap.ext fun x => ?_
  rw [←cons_tail x,←AlternatingMap.curryLeft_apply_apply]
  have y : ∑ j ∈ t, (f j).curryLeft (x 0) = 0 := by
    rw [←curry_sum,z,AlternatingMap.curryLeft_zero,LinearMap.zero_apply]
  rw [hs t ht _ (fun j hj => factor (hf j hj) _) y i hi]
  rfl

lemma narrower {L M : Submodule K V} (sub : L ≤ M) :
    strip M (h+1) ≤ strip L (h+1) :=
  fun _ hf => in_strip.mpr (sub.trans (in_strip.mp hf))

lemma localize (hs : Free s H h) (W : Submodule K V) :
    total s H (h+1) ⊓ strip W (h+1) =
      total s (fun i => H i ⊔ W) (h+1) := by
  apply le_antisymm
  · rintro x ⟨hx,hy⟩
    obtain ⟨f,hf,rfl⟩ := split_hull hx
    apply sum_le_hull
    intro i hi
    apply in_strip.mpr
    refine sup_le (in_strip.mp (hf i hi)) ?_
    intro v hv
    have z := LinearMap.mem_ker.mp (in_strip.mp hy hv)
    rw [curry_sum] at z
    exact hs s (Subset.refl _) _ (fun j hj => factor (hf j hj) _) z i hi
  · refine iSup_le fun i => iSup_le fun hi => le_inf ?_ (narrower le_sup_right)
    exact (narrower le_sup_left).trans (part_le (H := fun j => strip (H j) (h+1)) hi)

variable [FiniteDimensional K V]

lemma direct_rank (hs : Free s H h) :
    finrank K (total s H h) = ∑ i ∈ s, (cod (H i)).choose h := by
  rw [hs.rank]
  exact sum_congr rfl fun _ _ => rank_strip _

lemma extension_rank (hs : Free s H h) (W : Submodule K V) :
    finrank K ↥(total s H (h+1) ⊔ strip W (h+1)) +
      ∑ i ∈ s, (cod (H i ⊔ W)).choose (h+1) =
      (∑ i ∈ s, (cod (H i)).choose (h+1)) + (cod W).choose (h+1) := by
  have hm : Free s (fun i => H i ⊔ W) (h+1) :=
    (raise hs).mono (fun _ => narrower le_sup_left)
  have e := (total s H (h+1)).finrank_sup_add_finrank_inf_eq (strip W (h+1))
  rwa [localize hs, direct_rank hm, direct_rank (raise hs),rank_strip] at e

end ExteriorSieve
end
