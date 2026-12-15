import ExteriorSieve.Short

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι] {n a j : ℕ}

def planes (P : V →ₗ[K] (ι → W)) (i : ι) := (frame P i).ker

variable {P : V →ₗ[K] (ι → W)} {f : ι → Alt K W h}

omit [Fintype ι] in
lemma pull_strip (P : V →ₗ[K] (ι → W)) (i : ι) (sur : Surjective (frame P i))
    (b : Alt K W (h+1)) : pull (frame P i) (h+1) b ∈ strip (planes P i) (h+1) :=
  in_strip.mpr ((pull_range _ sur _).mp ⟨b,rfl⟩)

lemma extract (sur : ∀ i, Surjective (frame P i))
    (hbad : ¬Free univ (planes P) (h+1)) :
    ∃ f : ι → Alt K W (h+1), Rel P f ∧ (supp f).Nonempty := by
  by_contra bad
  apply hbad
  intro s _ x hx hz i hi
  let g (l : ι) := if l ∈ s then x l else 0
  have hg (l : ι) : g l ∈ strip (planes P l) (h+1) := by
    unfold g
    split
    next h' => exact hx _ h'
    next => exact Submodule.zero_mem _
  choose f hf using fun l => (pull_range _ (sur l) (g l)).mpr (in_strip.mp (hg l))
  have r : Rel P f := by
    unfold Rel
    simp_rw [hf]
    simp [g,hz]
  have z : f i = 0 := by
    by_contra nn
    exact bad ⟨f,r,i,mem_filter.mpr ⟨mem_univ _,nn⟩⟩
  simpa [z,g,hi] using (hf i).symm

lemma Rel.restrict (r : Rel P f) :
    ∑ i ∈ supp f, pull (frame P i) h (f i) = 0 := by
  apply Eq.trans _ r
  apply sum_subset (subset_univ _)
  intro i _ hi
  have z : f i = 0 := by simpa [supp] using hi
  rw [z,map_zero]

lemma large_support {f : ι → Alt K W (h+1)} (r : Rel P f)
    (hh : (supp f).Nonempty) (sur : ∀ i, Surjective (frame P i))
    (hp : ∀ s : Finset ι, s.card ≤ 2 → Free s (planes P) (h+1)) :
    3 ≤ (supp f).card := by
  by_contra! ht
  obtain ⟨i,hi⟩ := hh
  have e := hp (supp f) (by omega) _ (Subset.refl _)
    (fun j => pull (frame P j) (h+1) (f j)) (fun j _ => pull_strip P j (sur j) _)
    r.restrict i hi
  exact (mem_filter.mp hi).2 (pull_inj _ (sur i) _ (e.trans (map_zero _).symm))

lemma Rel.reindex (r : Rel P f) :
    ∃ e : Fin (supp f).card → ι, Injective e ∧
    Rel ((select K W e).comp P) (f ∘ e) ∧ ∀ j, (f ∘ e) j ≠ 0 := by
  let t := supp f
  let v := t.equivFin.symm
  let e := fun i => (v i).val
  refine ⟨e,Subtype.val_injective.comp v.injective, ?_,fun j => (mem_filter.mp (v j).property).2⟩
  let g : ι → Alt K V h := fun i => pull (frame P i) _ (f i)
  change ∑ j, (fun i : t => g i.val) (v j) = 0
  rw [v.sum_comp (fun i : t => g i.val)]
  exact ((sum_subtype t (fun _ => Iff.rfl) g).symm.trans r.restrict)

def sample (K : Type) [Field K] [Module K W] (x : Fin n → ι → W) :=
  (Pi.basisFun K (Fin n)).constr K x

omit [Fintype ι] in
lemma sample_row (x : Fin n → ι → W) (i : Fin n) :
    sample K x (Pi.basisFun K (Fin n) i) = x i :=
  Basis.constr_basis _ _ _ _

omit [Fintype ι] in
lemma sample_short [FiniteDimensional K W] {x : Fin n → ι → W}
    {e : Fin j → ι} (he : Injective e) (hb : a ≤ cod ((select K W e).comp (sample K x)).range) :
    short K j a x := by
  obtain ⟨D,hd,hc⟩ := quotient_test _ hb
  refine ⟨e,he,D,hd,?_⟩
  intro i
  exact hc ⟨Pi.basisFun K (Fin n) i,by rw [LinearMap.comp_apply,sample_row]⟩

end ExteriorSieve
end
