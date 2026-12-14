import LayerCriterion.Frame

/-! A rank-two test for each member of a finite adapted frame. -/
namespace LayerCriterion.Profile
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {ι : Type*} [DecidableEq ι]
variable {S : Finset ι} {U : Submodule R (ι → R)} {i : ι}

def off (i : ι) := cut (1:R) (Pi.single i 1) i

lemma off_apply (i : ι) (z : ι → R) : off i z = z - z i • (Pi.single i 1 : ι → R) := by
  simp [off,cut_apply]

omit [DecidableEq ι] in
lemma choice_pair (h : Resolves m) (U : Submodule R (ι → R)) (i : ι)
    (l : (ι → R) →ₗ[R] R) :
    ∃ a b : R, (a ∉ m ∨ b ∉ m) ∧
      ∀ u ∈ U, ∃ y ∈ U, y i = u i * a ∧ l y = u i * b := by
  let P := (LinearMap.proj i).prod l
  obtain ⟨⟨a,b⟩,g,k⟩ := h (U.map P)
  refine ⟨a,b,g,fun u hu => ?_⟩
  obtain ⟨y,hy,e⟩ := (k (P u) (mem_map_of_mem hu)).1
  exact ⟨y,hy,congrArg Prod.fst e,congrArg Prod.snd e⟩

omit [DecidableEq ι] in
lemma simultaneous (hm : m.IsPrime) (h : Resolves m) (U : Submodule R (ι → R))
    (i : ι) (S : Finset ι) (l : ι → (ι → R) →ₗ[R] R) :
    ∃ (a : R) (b : ι → R), (a ∉ m ∨ ∃ j ∈ S, b j ∉ m) ∧
      ∀ u ∈ U, ∀ j ∈ S, ∃ y ∈ U, y i = u i * a ∧ l j y = u i * b j := by
  by_cases e : S.Nonempty
  · choose x y k v using fun j => choice_pair h U i (l j)
    obtain ⟨j,hj,t,nt,z,hz,q⟩ := thin hm h S e x
    refine ⟨t*x j,fun j => z j * y j,?_,?_⟩
    · rcases k j with n|n
      · exact Or.inl (hm.mul_notMem nt n)
      · exact Or.inr ⟨j,hj,by change z j * y j ∉ m;rw [hz];exact hm.mul_notMem nt n⟩
    intro u hu k hk
    obtain ⟨w,hw,wi,wk⟩ := v k u hu
    refine ⟨z k • w,U.smul_mem _ hw,?_,?_⟩
    · rw [Pi.smul_apply, smul_eq_mul,wi,q k hk,mul_left_comm]
    rw [map_smul,smul_eq_mul,wk,mul_left_comm]
  exact ⟨1,0,.inl hm.one_notMem,fun _ _ j hj => (e ⟨j,hj⟩).elim⟩

lemma scalar_mem {x : ι → R} (hx : Supported S x) (e : ∀ i ∈ S, x i ∈ m)
    (l : (ι → R) →ₗ[R] R) : l x ∈ m := by
  have r : x = ∑ j ∈ S, x j • (Pi.single j 1 : ι → R) := by
    funext j
    by_cases h : j ∈ S
    · simp [Finset.sum_apply,Pi.single_apply,h]
    simp [Finset.sum_apply,Pi.single_apply,h,hx j h]
  rw [r,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul,smul_eq_mul]
  exact m.mul_mem_right _ (e i hi)

lemma assembled (hm : m.IsPrime) (h : Resolves m) (hi : i ∈ S)
    (onS : ∀ x ∈ U, Supported S x) (d : Frame m (S.erase i) (freeze U i)) :
    ∃ w : ι → R, Supported S w ∧ (∃ k ∈ S, w k ∉ m) ∧ ∀ u ∈ U, u i • w ∈ U := by
  obtain ⟨a,b,good,pick⟩ :=
    simultaneous hm h U i (S.erase i) (fun j => (d.l j).comp (off i))
  let e : ι → R := Pi.single i 1
  have ei : e i = 1 := by simp [e]
  have es : Supported S e := by
    intro k hk
    simp [e,show k ≠ i from fun n => hk (n ▸ hi)]
  let rest := ∑ j ∈ S.erase i, b j • d.v j
  have van (k : ι) (hk : k ∉ S.erase i) : rest k = 0 := by
    dsimp [rest]
    rw [Finset.sum_apply]
    exact sum_eq_zero fun j hj => by simp [d.onS _ hj k hk]
  let w := (d.t*a) • e + rest
  have ws : Supported S w := by
    intro k hk
    simp only [w,Pi.add_apply,Pi.smul_apply,es _ hk,smul_zero,zero_add]
    exact van _ (fun g => hk (mem_erase.mp g).2)
  refine ⟨w,ws,?_,?_⟩
  · by_contra! n
    have na : d.t*a ∈ m := by simpa [w,ei,van i (notMem_erase _ _)] using n i hi
    obtain ⟨j,hj,nj⟩ := good.resolve_left fun ne => hm.mul_notMem d.good ne na
    have l : d.l j rest = b j*d.t := by
      unfold rest
      rw [map_sum,sum_eq_single_of_mem j hj]
      · simp [d.base j hj j hj]
      intro k hk ne
      rw [map_smul,d.base j hj k hk,if_neg (Ne.symm ne),smul_zero]
    have c := scalar_mem ws n (d.l j)
    rw [show w = _ from rfl,map_add,map_smul,smul_eq_mul,l] at c
    exact hm.mul_notMem nj d.good ((m.add_mem_iff_right (m.mul_mem_right _ na)).mp c)
  intro u hu
  let z := a • u
  have zu := U.smul_mem a hu
  have zs : Supported S z := onS _ zu
  have reduced : Supported (S.erase i) (off i z) := cut_support ei es zs
  have eq : u i • w = d.t • z +
      ∑ j ∈ S.erase i, (u i * b j - d.l j (off i z)) • d.v j := by
    simp only [w,rest,smul_add,Finset.smul_sum,sub_smul,Finset.sum_sub_distrib]
    rw [← d.resolve _ reduced,off_apply,smul_sub]
    change u i • ((d.t*a) • e) + _ = d.t • z + (_ - (d.t • z - d.t • (z i • e)))
    rw [show z i = a * u i from rfl,← mul_smul,← mul_smul,
      show u i * (d.t*a) = d.t*(a*u i) by ac_rfl]
    simp only [mul_smul]
    abel
  rw [eq]
  apply U.add_mem (U.smul_mem _ zu)
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨y,hy,p,q⟩ := pick u hu j hj
  have yz : y-z ∈ freeze U i := by
    refine ⟨U.sub_mem hy zu,?_⟩
    change (y-z) i = 0
    simp [p,z,mul_comm]
  have cut : off i (y-z) = y-z := by
    rw [off_apply,show (y-z) i = 0 from yz.2,zero_smul,sub_zero]
  have r := (d.adapt _ hj _ yz).1
  rw [← cut,map_sub,map_sub, show d.l j (off i y) = _ from q] at r
  exact r

end
end LayerCriterion.Profile
