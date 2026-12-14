import LayerCriterion.Local

/-! Fraction-free coordinate elimination. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {ι : Type*}

def cut (s : R) (v : ι → R) (i : ι) : (ι → R) →ₗ[R] (ι → R) :=
  s • LinearMap.id - (LinearMap.proj i).smulRight v

lemma cut_apply (s : R) (v x : ι → R) (i : ι) :
    cut s v i x = s • x - x i • v := rfl

variable [DecidableEq ι]

lemma split_entry (hm : m.IsPrime) (h : ChainAt m)
    (S : Finset ι) (ne : S.Nonempty) (U : Submodule R (ι → R)) (fg : U.FG)
    (onS : ∀ u ∈ U, Supported S u) :
    ∃ i ∈ S, ∃ (s : R) (_ : s ∉ m) (v : ι → R) (a : R), v i = s ∧ Supported S v ∧
      a • v ∈ U ∧ (∀ x ∈ U, ∀ j, a ∣ s * x j) := by
  obtain ⟨u,hu,i,hi,s,ns,d⟩ := select_entry hm h S ne U fg onS
  choose f hf using d u hu
  let v : ι → R := fun j => if j = i then s else if j ∈ S then f j else 0
  refine ⟨i,hi,s,ns,v,u i,by simp [v],?_,?_,d⟩
  · intro j hj
    have hji : j ≠ i := by rintro rfl; contradiction
    simp [v,hji,hj]
  have e : u i • v = s • u := by
    funext j
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    by_cases hji : j = i
    · subst j; simp [v,mul_comm]
    by_cases hj : j ∈ S
    · simpa [v,hji,hj] using (hf j).symm
    simp [v,hji,hj,onS u hu j hj]
  rw [e]
  exact U.smul_mem s hu

lemma cut_support {i : ι} {s : R} {S : Finset ι} {v x : ι → R} (vi : v i = s)
    (hv : Supported S v) (hx : Supported S x) : Supported (S.erase i) (cut s v i x) := by
  intro j hj
  rw [cut_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  by_cases h : j = i
  · subst j; rw [vi,mul_comm,sub_self]
  have u : j ∉ S := fun a => hj (mem_erase.mpr ⟨h,a⟩)
  rw [hv _ u,hx _ u,mul_zero,mul_zero,sub_self]

omit [DecidableEq ι] in
lemma cut_preserve {U : Submodule R (ι → R)} {v : ι → R} {s a : R} {i : ι}
    (av : a • v ∈ U) (d : ∀ x ∈ U, ∀ j, a ∣ s * x j) :
    ∀ x ∈ U.map (cut s v i), s • x ∈ U := by
  rintro x ⟨y,hy,rfl⟩
  obtain ⟨c,hc⟩ := d y hy i
  rw [cut_apply, smul_sub, ← mul_smul s (y i), hc, mul_comm a c, mul_smul]
  exact U.sub_mem (U.smul_mem _ (U.smul_mem _ hy)) (U.smul_mem _ av)

omit [DecidableEq ι] in
lemma cut_divides {U : Submodule R (ι → R)} {v : ι → R} {s a : R} {i : ι}
    (d : ∀ x ∈ U, ∀ j, a ∣ s * x j) :
    ∀ x ∈ U.map (cut s v i), ∀ j, a ∣ s * x j := by
  rintro x ⟨y,hy,rfl⟩ j
  rw [cut_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_sub,← mul_assoc s (y i)]
  exact dvd_sub (dvd_mul_of_dvd_right (d y hy j) _) (dvd_mul_of_dvd_left (d y hy i) _)

end
end LayerCriterion
