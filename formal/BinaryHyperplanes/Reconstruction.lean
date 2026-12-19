import BinaryHyperplanes.Hyperplane
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Reconstruction from hyperplane singularity data: the normalized
binary tensor defines the permutation whose components are the test bits. -/

noncomputable section
open Module Function Finset

namespace BinaryHyperplanes.Reconstruction

set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

abbrev Tensor (V : Type*) [AddCommGroup V] [Module K V] := V →ₗ[K] V →ₗ[K] V

def polar (B : Tensor V) (c : Dual K V) : V →ₗ[K] Dual K V where
  toFun x := c.comp (B x)
  map_add' x y := by ext z; simp
  map_smul' r x := by ext z; simp

omit [FiniteDimensional K V] in
@[simp] theorem polar_apply (B : Tensor V) (c : Dual K V) (x y : V) :
    polar B c x y=c (B x y) := rfl

theorem nondegenerate (B : Tensor V) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    {c : Dual K V} (hc : c≠0) : Function.Injective (polar B c) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra nx
  have bx : Function.Injective (B x) :=
    (injective_iff_map_eq_zero _).mpr (fun y hy => (nz x y hy).resolve_left nx)
  have sur : Function.Surjective (B x) :=
    (LinearMap.injective_iff_surjective (f:=B x)).mp bx
  apply hc
  ext y
  obtain ⟨q,rfl⟩ := sur y
  exact LinearMap.congr_fun hx q

def polarEquiv (B : Tensor V) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (c : Dual K V) (hc : c≠0) : V ≃ₗ[K] Dual K V :=
  LinearEquiv.ofBijective (polar B c)
    ⟨nondegenerate B nz hc,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank K V = finrank K (Dual K V) from Subspace.dual_finrank_eq.symm)).mp
      (nondegenerate B nz hc)⟩

def pivot (B : Tensor V) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0) (c : Dual K V) : V := by
  classical
  exact if hc : c=0 then 0 else (polarEquiv B nz c hc).symm c

theorem pivot_spec (B : Tensor V) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (c : Dual K V) : polar B c (pivot B nz c)=c := by
  by_cases hc : c=0
  · subst c
    rw [pivot,dif_pos rfl,map_zero]
  · rw [pivot,dif_neg hc]
    exact (polarEquiv B nz c hc).apply_symm_apply c

omit [FiniteDimensional K V] in
theorem binary_add_self (x : V) : x+x=0 := by
  rw [←two_smul K x,show (2:K)=0 by decide,zero_smul]

omit [FiniteDimensional K V] in
theorem kernel_shift (B : Tensor V) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (norm : ∀ x,B x x=x) (x : V) :
    (B x + LinearMap.id).ker = Submodule.span K {x} := by
  ext y
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  change (B x y+y=0) ↔ ∃ r:K, r • x=y
  constructor
  · intro eq
    have zero : B (x+y) y=0 := by rw [map_add,LinearMap.add_apply,norm,eq]
    rcases nz _ _ zero with xy|yy
    · have yy : y=x := by
        have m := congrArg (x+·) xy
        simpa only [←add_assoc,binary_add_self,zero_add,add_zero] using m
      exact ⟨1,by simpa using yy.symm⟩
    · exact ⟨0,by simpa using yy.symm⟩
  · rintro ⟨r,rfl⟩
    rcases bit r with z|o
    · simp [z]
    · simpa [o,norm] using binary_add_self x

theorem range_shift_codim_one (B : Tensor V) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (norm : ∀ x,B x x=x) {x : V} (nx : x≠0) :
    finrank K (B x + LinearMap.id).range + 1 = finrank K V := by
  have rk := (B x + LinearMap.id).finrank_range_add_finrank_ker
  rw [kernel_shift B nz norm,finrank_span_singleton nx] at rk
  exact rk

theorem pivot_surjective (B : Tensor V) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (norm : ∀ x,B x x=x) : Surjective (pivot B nz) := by
  intro x
  by_cases hx : x=0
  · subst x
    exact ⟨0,by simp [pivot]⟩
  let R := (B x + LinearMap.id).range
  obtain ⟨c,hc,hann,_⟩ :=
    normal_of_map R.subtype R.subtype_injective (range_shift_codim_one B nz norm hx)
  have h : ∀ y, c (B x y)=c y := by
    intro y
    have val : B x y+y ∈ R := ⟨y,by simp⟩
    have z : c (B x y + y)=0 := (hann _).mpr ⟨⟨_,val⟩,rfl⟩
    have q := congrArg (· + c y) z
    simpa only [map_add,add_assoc,binary_add_self,add_zero,zero_add] using q
  refine ⟨c,(nondegenerate B nz hc) ?_⟩
  rw [pivot_spec]
  exact (LinearMap.ext h).symm


theorem pivot_bijective (B : Tensor V) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (norm : ∀ x,B x x=x) : Bijective (pivot B nz) := by
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Dual K V) := Module.finite_of_finite K
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (Dual K V)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · exact pivot_surjective B nz norm
  · calc
      Fintype.card (Dual K V)=2^finrank K V := card_dual V
      _=Fintype.card V := by rw [Module.card_eq_pow_finrank (K:=K) (V:=V),ZMod.card]

omit [FiniteDimensional K V] in
theorem functional_zero_or_eq {c e : Dual K V} (ne : e≠0)
    (h : ∀ x, e x=0 → c x=0) : c=0 ∨ c=e := by
  obtain ⟨u,hu⟩ := hit _ ne
  have z (x : V) : c x=e x*c u := by
    have m : e (x - e x • u)=0 := by
      change e (x - e x • u)=_
      simp [hu]
    have v := h (x - e x • u) m
    simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] using v
  rcases bit (c u) with h0|h1
  · exact Or.inl (LinearMap.ext (fun x => by simp [z x,h0]))
  · exact Or.inr (LinearMap.ext (fun x => by simp [z x,h1]))

/-- The form is nondegenerate on ker e, expressed directly in terms
of both test vectors lying in the input hyperplane. -/
def testNondegenerate (B : Tensor V) (c e : Dual K V) : Prop :=
  ∀ x, e x=0 → (∀ y, e y=0 → c (B x y)=0) → x=0

theorem test_is_component (B : Tensor V) (symm : ∀ x y,B x y=B y x)
    (nz : ∀ x y,B x y=0 → x=0 ∨ y=0) (norm : ∀ x,B x x=x)
    (dim : 2≤finrank K V) (c e : Dual K V) (he : e≠0) :
    testNondegenerate B c e ↔ e (pivot B nz c)=1 := by
  by_cases hc : c=0
  · subst c
    have hrel := dimker e he
    have hpos : 0<finrank K e.ker := by omega
    haveI : Nontrivial e.ker := (Module.finrank_pos_iff (R:=K)).mp hpos
    obtain ⟨q,hq⟩ := exists_ne (0:e.ker)
    have bad : ¬testNondegenerate B 0 e := by
      intro b
      have eq := b q.val q.property (by simp)
      exact hq (Subtype.ext eq)
    simp [pivot,bad]
  have hin := nondegenerate B nz hc
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank K V = finrank K (Dual K V) from Subspace.dual_finrank_eq.symm)).mp hin
  obtain ⟨v,hv⟩ := sur e
  have vne : v≠0 := by
    intro ev
    apply he
    rw [ev,map_zero] at hv
    exact hv.symm
  have bitEq : e v=e (pivot B nz c) := by
    calc
      e v = polar B c v v := congrArg (fun q : Dual K V => q v) hv.symm
      _ = c v := by simp [norm]
      _ = polar B c (pivot B nz c) v := congrArg (fun q : Dual K V => q v) (pivot_spec B nz c).symm
      _ = polar B c v (pivot B nz c) := by simp only [polar_apply,symm v (pivot B nz c)]
      _ = _ := congrArg (fun q : Dual K V => q (pivot B nz c)) hv
  constructor
  · intro test
    apply (bit _).resolve_left
    intro eq
    have zv := test v (bitEq.trans eq) (fun y hy => by
      exact (congrArg (fun q : Dual K V => q y) hv).trans hy)
    exact vne zv
  · intro yes x hx hz
    rcases functional_zero_or_eq (c:=polar B c x) he (by simpa only [polar_apply] using hz) with z|eq
    · exact hin (z.trans (map_zero _).symm)
    · have xv : x=v := hin (eq.trans hv.symm)
      rw [xv,bitEq,yes] at hx
      exact (one_ne_zero hx).elim


omit [FiniteDimensional K V] in
private theorem det_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Tensor V) (symm : ∀ x y,B x y=B y x) (c e : Dual K V)
    (b : Basis ι K e.ker) :
    (pencil (table (restrict B e.ker) b) c).det=0 ↔ ¬testNondegenerate B c e := by
  rw [singular (B:=restrict B e.ker) (fun x y => symm x y) b]
  constructor
  · rintro ⟨x,hx,h⟩ H
    have ex : x.val=0 := H x.val x.property (fun y hy => h ⟨y,hy⟩)
    exact hx (Subtype.ext ex)
  · intro h
    unfold testNondegenerate at h
    push Not at h
    obtain ⟨x,hx,h,y⟩ := h
    exact ⟨⟨x,hx⟩,fun z => y (congrArg Subtype.val z),fun w => h w.val w.property⟩

omit [FiniteDimensional K V] in
private theorem regular_of_nz (B : Tensor V) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0) :
    Regular B := fun x hx =>
  (injective_iff_map_eq_zero _).mpr fun y h => (nz x y h).resolve_left hx

/-- The known Gram identity implies that two tensors with identical test
bits agree after any functional on the kernel of that functional. -/
theorem test_agree_on_kernel (B B' : Tensor V)
    (s : ∀ x y,B x y=B y x) (s' : ∀ x y,B' x y=B' y x)
    (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (nz' : ∀ x y,B' x y=0 → x=0 ∨ y=0)
    (norm : ∀ x,B x x=x) (norm' : ∀ x,B' x x=x)
    (dim : 4≤finrank K V)
    (bits : ∀ c e, e≠0 → (testNondegenerate B c e ↔ testNondegenerate B' c e))
    {e : Dual K V} {x y : V} (ex : e x=0) (ey : e y=0) :
    e (B x y)=e (B' x y) := by
  classical
  by_cases ez : e=0
  · simp [ez]
  let U := e.ker
  have cod : finrank K U + 1 = finrank K V := dimker e ez
  haveI : Nontrivial U := (finrank_pos_iff (R:=K)).mp (by omega)
  haveI : Finite U := Module.finite_of_finite K
  haveI : Finite (Dual K V) := Module.finite_of_finite K
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite (Dual K V)
  let b := finBasis K U
  have h := restricted_regular (regular_of_nz B nz) U
  have h' := restricted_regular (regular_of_nz B' nz') U
  obtain ⟨q,hq⟩ := hit e ez
  have qn : q≠0 := by intro z; simp [z] at hq
  let Z := defects (table (restrict B U) b) q
  let Z' := defects (table (restrict B' U) b) q
  have eqZ : Z=Z' := by
    ext c
    simp only [Z,Z',mem_defects]
    have sameZ := (det_zero_iff B s c e b).trans
      ((not_congr (bits c e ez)).trans (det_zero_iff B' s' c e b).symm)
    have de : (pencil (table (restrict B U) b) c).det =
        (pencil (table (restrict B' U) b) c).det := by
      rcases bit ((pencil (table (restrict B U) b) c).det) with z|o
      · exact z.trans (sameZ.mp z).symm
      · exact o.trans ((bit _).resolve_left (fun hz => one_ne_zero (o.symm.trans (sameZ.mpr hz)))).symm
    rw [de]
  obtain ⟨P⟩ := parameters h cod
  have size := P.size (fun a b => s a b) h
    (restricted_thin (regular_of_nz B nz) rfl U cod) b (exists_ne 0) cod qn
  have even : ∑ _ ∈ Z, (1 : K)=0 := by
    change ∑ _ ∈ defects (table (restrict B U) b) q, (1:K)=0
    rw [sum_const,nsmul_eq_mul,size,Nat.cast_mul,
      show ((2:ℕ):K)=0 from ZMod.natCast_self _,zero_mul,zero_mul]
  have even' : ∑ _ ∈ Z', (1 : K)=0 := eqZ ▸ even
  obtain ⟨z,zn,zd,g⟩ := intrinsic (B:=restrict B U) (fun a b => s a b) h cod dim b q even
  obtain ⟨z',zn',zd',g'⟩ := intrinsic (B:=restrict B' U) (fun a b => s' a b) h' cod dim b q even'
  have ze : z=e := (functional_zero_or_eq ez (fun a ha => by
    have hh : z (B a a)=0 := zd ⟨a,ha⟩
    simpa only [norm] using hh)).resolve_left zn
  have ze' : z'=e := (functional_zero_or_eq ez (fun a ha => by
    have hh : z' (B' a a)=0 := zd' ⟨a,ha⟩
    simpa only [norm'] using hh)).resolve_left zn'
  have u := g ⟨x,ex⟩ ⟨y,ey⟩
  have v := g' ⟨x,ex⟩ ⟨y,ey⟩
  change ∑ c ∈ Z, c (B x x)*c (B y y)=z (B x y) at u
  change ∑ c ∈ Z', c (B' x x)*c (B' y y)=z' (B' x y) at v
  rw [norm,norm,ze] at u
  rw [norm',norm',ze',←eqZ] at v
  exact u.symm.trans v


omit [FiniteDimensional K V] in
/-- If an alternating binary bilinear map always belongs to the input
two-plane, its only possible form is f(x)y+f(y)x. Testing annihilating
functionals is sufficient for this coefficient argument. -/
theorem alternating_two_plane {ι : Type*} [Nontrivial ι]
    (b : Basis ι K V) (P : Tensor V)
    (symm : ∀ x y,P x y=P y x) (diag : ∀ x,P x x=0)
    (h : ∀ x y (c : Dual K V), c x=0 → c y=0 → c (P x y)=0) :
    ∃ f : Dual K V, ∀ x y,P x y=f x • y + f y • x := by
  classical
  choose g hg using fun j : ι => exists_ne j
  let d (j : ι) := b.coord (g j) (P (b (g j)) (b j))
  let f := b.constr K d
  have fi (j : ι) : f (b j)=d j := b.constr_basis K d j
  have css (i : ι) : b.coord i (b i)=1 := by simp [Basis.coord_apply]
  have cso (i j : ι) (e : j≠i) : b.coord i (b j)=0 := by simp [Basis.coord_apply,e]
  have off (i j k : ι) (ik : i≠k) (jk : j≠k) : b.coord k (P (b i) (b j))=0 :=
    h _ _ (b.coord k) (cso _ _ ik) (cso _ _ jk)
  have agree (i j : ι) (ij : i≠j) : b.coord i (P (b i) (b j))=d j := by
    by_cases eq : i=g j
    · subst i
      rfl
    let c := b.coord i+b.coord (g j)
    have a : c (b i+b (g j))=0 := by
      simp only [c,LinearMap.add_apply,map_add,css,cso _ _ eq,cso _ _ (Ne.symm eq),
        add_zero,zero_add,twice]
    have q : c (b j)=0 := by
      simp only [c,LinearMap.add_apply,cso _ _ (Ne.symm ij),cso _ _ (hg j).symm,add_zero]
    have hv := h _ _ c a q
    simp only [c,LinearMap.add_apply,map_add,off i j (g j) eq (hg j).symm,
      off (g j) j i (Ne.symm eq) (Ne.symm ij),add_zero,zero_add] at hv
    have e := congrArg (·+d j) hv
    change b.coord i (P (b i) (b j))+d j+d j=0+d j at e
    simpa only [add_assoc,twice,add_zero,zero_add] using e
  have bas (i j : ι) : P (b i) (b j)=f (b i) • b j + f (b j) • b i := by
    by_cases e : i=j
    · subst j
      rw [diag,binary_add_self]
    apply b.ext_elem
    intro k
    change b.coord k (P (b i) (b j))=b.coord k (f (b i) • b j + f (b j) • b i)
    rw [map_add,map_smul,map_smul,fi,fi,smul_eq_mul,smul_eq_mul]
    by_cases ki : k=i
    · subst k
      rw [agree i j e,cso _ _ (Ne.symm e),css,mul_zero,mul_one,zero_add]
    by_cases kj : k=j
    · subst k
      rw [symm (b i) (b j),agree j i (Ne.symm e),css,cso _ _ e,mul_one,mul_zero,add_zero]
    rw [off _ _ _ (Ne.symm ki) (Ne.symm kj),cso _ _ (Ne.symm kj),cso _ _ (Ne.symm ki),mul_zero,mul_zero,add_zero]
  have row (i : ι) : P (b i)=f (b i) • LinearMap.id+f.smulRight (b i) := by
    apply b.ext
    intro j
    exact bas i j
  refine ⟨f,fun x y => ?_⟩
  have col : P.flip y=f.smulRight y+f y • LinearMap.id := by
    apply b.ext
    intro i
    exact LinearMap.congr_fun (row i) y
  exact LinearMap.congr_fun col x


/-- In dimension at least four, all hyperplane singularity bits
determine the normalized binary division tensor. -/
theorem reconstruct (B B' : Tensor V)
    (s : ∀ x y,B x y=B y x) (s' : ∀ x y,B' x y=B' y x)
    (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (nz' : ∀ x y,B' x y=0 → x=0 ∨ y=0)
    (norm : ∀ x,B x x=x) (norm' : ∀ x,B' x x=x)
    (dim : 4≤finrank K V)
    (bits : ∀ c e, e≠0 → (testNondegenerate B c e ↔ testNondegenerate B' c e)) :
    B=B' := by
  classical
  have dim2 : 2≤finrank K V := by omega
  have peq (c : Dual K V) : pivot B nz c=pivot B' nz' c := by
    apply Module.eval_apply_injective K
    ext e
    change e (pivot B nz c)=e (pivot B' nz' c)
    by_cases he : e=0
    · simp [he]
    have eq := (test_is_component B s nz norm dim2 c e he).symm.trans
      ((bits c e he).trans (test_is_component B' s' nz' norm' dim2 c e he))
    rcases bit (e (pivot B nz c)) with z|o
    · exact z.trans ((bit _).resolve_right (fun h => zero_ne_one (z.symm.trans (eq.mpr h)))).symm
    · exact o.trans (eq.mp o).symm
  let P : Tensor V := B+B'
  letI : Nontrivial (Fin (finrank K V)) :=
    ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun hh => by have e := congrArg Fin.val hh; simp at e⟩⟩
  obtain ⟨f,hf⟩ := alternating_two_plane (finBasis K V) P
    (fun x y => by simp only [P,LinearMap.add_apply,s x y,s' x y])
    (fun x => by simp only [P,LinearMap.add_apply,norm,norm',binary_add_self])
    (fun x y e ex ey => by
      simp only [P,LinearMap.add_apply,map_add,test_agree_on_kernel B B' s s' nz nz'
        norm norm' dim bits ex ey,binary_add_self])
  have forces (c : Dual K V) (pc : f (pivot B nz c)=1) : c=f := by
    have cn : c≠0 := by
      intro z
      subst c
      simp [pivot] at pc
    let v := pivot B nz c
    have cv (w : V) : c w=f w*c v := by
      have h₁ : c (B v w)=c w := congrArg (fun d : Dual K V => d w) (pivot_spec B nz c)
      have hlin : polar B' c v=c := by
        change polar B' c (pivot B nz c)=c
        rw [peq]
        exact pivot_spec B' nz' c
      have h₂ : c (B' v w)=c w := LinearMap.congr_fun hlin w
      have hp : c (P v w)=0 := by simp only [P,LinearMap.add_apply,map_add,h₁,h₂,twice]
      rw [hf,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,show f v=1 from pc,one_mul] at hp
      have e := congrArg (·+f w*c v) hp
      simpa only [add_assoc,twice,zero_add,add_zero] using e
    have one : c v=1 := (bit _).resolve_left fun h => cn (LinearMap.ext (fun w => by simp [cv w,h]))
    exact LinearMap.ext fun w => by simp [cv w,one]
  have z : f=0 := by
    by_contra h
    obtain ⟨x,hx⟩ := hit f h
    have hdim := dimker f h
    haveI : Nontrivial f.ker := (finrank_pos_iff (R:=K)).mp (by omega)
    obtain ⟨y,hy⟩ := exists_ne (0:f.ker)
    have hxy : f (x+y.val)=1 := by rw [map_add,hx,show f y.val=0 from y.property,add_zero]
    obtain ⟨a,ha⟩ := pivot_surjective B nz norm x
    obtain ⟨b,hb⟩ := pivot_surjective B nz norm (x+y.val)
    have ea : a=f := forces a (by rwa [ha])
    have eb : b=f := forces b (by rwa [hb])
    rw [ea] at ha; rw [eb] at hb
    have e : y.val=0 := add_left_cancel ((ha.symm.trans hb).symm.trans (add_zero x).symm)
    exact hy (Subtype.ext e)
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have eq := hf x y
  simp only [z,LinearMap.zero_apply,zero_smul,add_zero,P,LinearMap.add_apply] at eq
  have e := congrArg (· + B' x y) eq
  simpa only [add_assoc,binary_add_self,add_zero,zero_add] using e

end BinaryHyperplanes.Reconstruction
