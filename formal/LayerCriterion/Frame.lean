import LayerCriterion.Ruler

/-! A denominator-cleared adapted frame, even for infinitely many relations.
The two resolution identities are imposed on the indicated free summand. -/
namespace LayerCriterion.Profile
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {ι : Type*} [DecidableEq ι]
variable {S : Finset ι} {U : Submodule R (ι → R)} {i : ι}

structure Frame (m : Ideal R) (S : Finset ι) (U : Submodule R (ι → R)) where
  t : R
  good : t ∉ m
  v : ι → (ι → R)
  l : ι → (ι → R) →ₗ[R] R
  onS : ∀ j ∈ S, Supported S (v j)
  base : ∀ j ∈ S, ∀ k ∈ S, l j (v k) = if j = k then t else 0
  resolve : ∀ z, Supported S z → t • z = ∑ j ∈ S, l j z • v j
  adapt : ∀ j ∈ S, ∀ z ∈ U, l j z • v j ∈ U

def freeze (U : Submodule R (ι → R)) (i : ι) := U ⊓ (LinearMap.proj i : (ι → R) →ₗ[R] R).ker

lemma freeze_on (onS : ∀ x ∈ U, Supported S x) (j : ι) :
    ∀ x ∈ freeze U j, Supported (S.erase j) x := by
  intro x hx k hk
  by_cases e : k = j
  · subst k;exact hx.2
  exact onS _ hx.1 k (fun a => hk (mem_erase.mpr ⟨e,a⟩))

lemma base_frame (hm : m.IsPrime) (U : Submodule R (ι → R)) : Nonempty (Frame m ∅ U) := by
  refine ⟨⟨1,hm.one_notMem,0,0,by simp,by simp,?_,by simp⟩⟩
  intro z hz
  simp only [sum_empty,one_smul]
  funext i
  exact hz i (by simp)

lemma join (hm : m.IsPrime) (hi : i ∈ S) (v : (ι → R)) (hv : Supported S v)
    (nv : v i ∉ m) (kill : ∀ u ∈ U, u i • v ∈ U)
    (d : Frame m (S.erase i) (freeze U i)) :
    Nonempty (Frame m S U) := by
  let t := v i
  let P := cut t v i
  let L := Function.update (fun j => (d.l j).comp P) i (d.t • LinearMap.proj i)
  let w := Function.update d.v i v
  have j0 (j : ι) (hj : j ∈ S.erase i) : P (d.v j) = t • d.v j := by
    have z := d.onS j hj i (notMem_erase _ _)
    simp [P,cut_apply,z]
  have n (j : ι) (hj : j ∈ S.erase i) : j ≠ i := (mem_erase.mp hj).1
  refine ⟨⟨d.t*t,hm.mul_notMem d.good nv,w,L,?_,?_,?_,?_⟩⟩
  · intro j hj
    by_cases e : j=i
    · subst j;simpa [w] using hv
    rw [show w = Function.update d.v i v from rfl,Function.update_of_ne e]
    exact fun k hk => d.onS _ (mem_erase.mpr ⟨e,hj⟩) k (fun p => hk (mem_erase.mp p).2)
  · intro j hj k hk
    by_cases a : j=i
    · subst j
      by_cases b : k=i
      · subst k;simp [L,w,t]
      have z := d.onS _ (mem_erase.mpr ⟨b,hk⟩) i (notMem_erase _ _)
      simp [L,w,z,b,Ne.symm b]
    by_cases b : k=i
    · subst k
      simp [L,w,a,P,cut_apply,t]
    have h' := mem_erase.mpr ⟨b,hk⟩
    have z := d.base _ (mem_erase.mpr ⟨a,hj⟩) _ h'
    simp only [L,w,Function.update_of_ne a,Function.update_of_ne b,
      LinearMap.comp_apply,j0 _ h',map_smul,smul_eq_mul,z]
    split <;> simp [mul_comm]
  · intro z hz
    rw [← Finset.add_sum_erase _ _ hi]
    have e : ∑ j ∈ S.erase i, L j z • w j = d.t • P z := by
      rw [d.resolve _ (cut_support rfl hv hz)]
      exact sum_congr rfl fun j hj => by simp [L,w,n j hj,P,t]
    rw [e]
    simp only [L,w,Function.update_self,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,P,cut_apply,smul_sub,mul_smul]
    abel
  · intro j hj z hz
    by_cases e : j=i
    · subst j
      simp only [L,w,Function.update_self,LinearMap.smul_apply,LinearMap.proj_apply,
        smul_eq_mul,mul_smul]
      exact U.smul_mem _ (kill _ hz)
    have p : P z ∈ freeze U i := by
      refine ⟨U.sub_mem (U.smul_mem _ hz) (kill _ hz),?_⟩
      change P z i = 0
      simp [P,cut_apply,t,mul_comm]
    simp only [L,w,Function.update_of_ne e,LinearMap.comp_apply]
    exact (d.adapt _ (mem_erase.mpr ⟨e,hj⟩) _ p).1


end
end LayerCriterion.Profile
