import LayerCriterion.Delete

/-! A primitive functional with values modulo the full annihilator.
All denominators are cleared in the base ring. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {ι : Type*}

lemma primitive (hm : m.IsPrime) (h : ChainAt m) (S : Finset ι) (ne : S.Nonempty)
    (U : Submodule R (ι → R)) (fg : U.FG) (onS : ∀ u ∈ U, Supported S u) :
    ∃ l : (ι → R) →ₗ[R] R, (∃ x, Supported S x ∧ l x ∉ m) ∧
      ∀ x ∈ U, ∀ w, Supported S w → l x • w ∈ U := by
  classical
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    obtain ⟨i,hi,s,ns,v,a,vi,vs,av,d⟩ := split_entry hm h S ne U fg onS
    let P := cut s v i
    have scale (x : ι → R) : s • x = P x + x i • v := by
      rw [show P = cut s v i from rfl,cut_apply,sub_add_cancel]
    by_cases h₀ : (S.erase i).Nonempty
    · have PS (x : ι → R) (hx : Supported S x) : Supported (S.erase i) (P x) :=
        cut_support vi vs hx
      have pu : ∀ x ∈ U.map P, Supported (S.erase i) x := by
        rintro _ ⟨x,hx,rfl⟩; exact PS _ (onS _ hx)
      obtain ⟨l,⟨z,hz,nz⟩,full⟩ := ih _ (erase_ssubset hi) h₀ (U.map P) (fg.map P) pu
      have nt := hm.mul_notMem ns ns
      refine ⟨(s*s) • l.comp P,⟨z,?_,?_⟩,?_⟩
      · exact fun j hj => hz j (fun e => hj (mem_erase.mp e).2)
      · have pz : P z = s • z := by
          rw [show P = cut s v i from rfl,cut_apply, hz i (notMem_erase _ _),zero_smul,sub_zero]
        rw [LinearMap.smul_apply,LinearMap.comp_apply, pz, map_smul,smul_eq_mul,smul_eq_mul]
        exact hm.mul_notMem nt (hm.mul_notMem ns nz)
      intro x hx w hw
      have px := Submodule.mem_map_of_mem (f:=P) hx
      have d' : a ∣ s * l (P x) := by
        have hv : ∀ j, a ∣ s * P x j := cut_divides d _ px
        choose f hf using hv
        have e : s • P x = a • f := by ext j;exact hf j
        exact ⟨l f,by simpa [smul_eq_mul] using congrArg l e⟩
      obtain ⟨b,hb⟩ := d'
      have u := cut_preserve av d _ (full _ px _ (PS _ hw))
      rw [LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,mul_assoc,
          mul_comm s (s * _),mul_smul,scale,smul_add]
      refine U.add_mem ?_ ?_
      · rw [mul_smul]; exact u
      · rw [hb, mul_comm a b,mul_smul,smul_comm a]
        exact U.smul_mem _ (U.smul_mem _ av)
    · refine ⟨(s*s) • (LinearMap.proj i),⟨v,vs,?_⟩,?_⟩
      · change s*s*v i ∉ m
        rw [vi]
        exact hm.mul_notMem (hm.mul_notMem ns ns) ns
      intro x hx w hw
      have e : P w = 0 := by
        funext j
        exact cut_support vi vs hw _ (fun h => h₀ ⟨j,h⟩)
      obtain ⟨b,hb⟩ := d x hx i
      change (s*s*x i) • w ∈ U
      rw [mul_assoc,mul_comm s (s * _),mul_smul,scale,e,zero_add,
          hb,mul_comm a b,mul_smul,smul_comm a]
      exact U.smul_mem _ (U.smul_mem _ av)

end
end LayerCriterion
