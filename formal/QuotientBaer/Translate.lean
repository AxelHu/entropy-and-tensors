import QuotientBaer.Basics

/-! The scalar formulation incurs no growth in the number of generators. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


def first (I : Ideal R) : (R × R) →ₛₗ[Ideal.Quotient.mk I] R ⧸ I where
  toFun z := Ideal.Quotient.mk I z.1
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_mul _ _ _

lemma SI.solve_at (h : SI (R ⧸ I) κ) (k : Size U κ) (g : Consistent I U) :
    Scalar I U := by
  let p := Ideal.Quotient.mk I
  let J := U.map (first I)
  have v (x : J) : ∃ z ∈ U, p z.1 = x.val := x.property
  choose w l a using v
  let f (x : J) := p (w x).2
  have at_row (x : J) {z : R × R} (t : z ∈ U) (e : p z.1 = x.val) : f x = p z.2 := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    exact g _ (U.sub_mem (l x) t) ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      ((a x).trans e.symm))
  let F : J →ₗ[R ⧸ I] R ⧸ I :=
    { toFun := f
      map_add' := by
        intro x y
        rw [at_row _ (U.add_mem (l x) (l y)) (by rw [Prod.fst_add,map_add,a,a];rfl)]
        exact map_add p _ _
      map_smul' := by
        intro b x
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [at_row _ (U.smul_mem r (l x)) (by rw [Prod.smul_fst,smul_eq_mul,map_mul,a];rfl)]
        exact map_mul p _ _ }
  obtain ⟨t,u⟩ := h J (image_size k _) F
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨s,fun z hz => (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp ?_⟩
  let x : J := ⟨p z.1,z,hz,rfl⟩
  rw [map_mul]
  exact (at_row x hz rfl).symm.trans (u x).symm

lemma AllSI.solves (h : AllSI R κ) : Solves R κ :=
  fun I _ k => (h I).solve_at k

lemma Solves.all (h : Solves R κ) : AllSI R κ := by
  rintro I J ⟨s,k,hs⟩ f
  let p := Ideal.Quotient.mk I
  let u (x : s) : J := ⟨x.val,hs ▸ (subset_span x.property : x.val ∈ span (R ⧸ I) s)⟩
  choose a ha using fun x : s => Ideal.Quotient.mk_surjective (u x).val
  choose b hb using fun x : s => Ideal.Quotient.mk_surjective (f (u x))
  let r (x : s) := (a x,b x)
  let V := span R (Set.range r)
  have v (z : R × R) (hz : z ∈ V) : ∃ y : J, p z.1 = y.val ∧ p z.2 = f y := by
    induction hz using Submodule.span_induction with
    | mem z l =>
      obtain ⟨x,rfl⟩ := l
      exact ⟨u x,ha x,hb x⟩
    | zero => exact ⟨0,map_zero p,by rw [map_zero];exact map_zero p⟩
    | add z w _ _ l q =>
      obtain ⟨x,l,e⟩ := l
      obtain ⟨y,m,d⟩ := q
      exact ⟨x+y,by rw [Prod.fst_add,map_add,l,m];rfl,by rw [Prod.snd_add,map_add,e,d,map_add]⟩
    | smul a z _ l =>
      obtain ⟨x,l,e⟩ := l
      exact ⟨p a • x,by rw [Prod.smul_fst,smul_eq_mul,map_mul,l];rfl,
        by rw [Prod.smul_snd,smul_eq_mul,map_mul,e,map_smul];rfl⟩
  have ss : Size V κ := ⟨_,(mk_range_le (f := r)).trans k,rfl⟩
  have g : Consistent I V := by
    intro z hz t
    obtain ⟨y,l,e⟩ := v z hz
    have q : y = 0 := Subtype.ext (l.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr t))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (e.trans (by rw [q,map_zero]))
  obtain ⟨t,bound⟩ := h I V ss g
  refine ⟨p t,fun x => ?_⟩
  have y : x.val ∈ span (R ⧸ I) s := by rw [hs];exact x.property
  suffices ∀ a ∈ span (R ⧸ I) s, ∀ y : J, y.val = a → a * p t = f y by exact this _ y x rfl
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z l =>
    intro w e
    let i : s := ⟨z,l⟩
    have j := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      (bound (r i) (subset_span (Set.mem_range_self _)))
    change p (b i) = p (a i * t) at j
    have a' : p (a i) = z := ha i
    have b' : p (b i) = f w := (hb i).trans (congrArg f (Subtype.ext e.symm))
    rw [map_mul,a',b'] at j
    exact j.symm
  | zero =>
    intro w e
    rw [zero_mul,show w = 0 from Subtype.ext e,map_zero]
  | add z w hz hw l q =>
    have az : z ∈ J := hs ▸ hz
    have aw : w ∈ J := hs ▸ hw
    intro a e
    rw [show a = ⟨z,az⟩ + (⟨w,aw⟩ : J) from Subtype.ext e,add_mul,map_add,l ⟨z,az⟩ rfl,q ⟨w,aw⟩ rfl]
  | smul c z hz l =>
    have az : z ∈ J := hs ▸ hz
    intro a e
    rw [show a = c • (⟨z,az⟩ : J) from Subtype.ext e,map_smul,smul_eq_mul,mul_assoc,l ⟨z,az⟩ rfl]
    rfl

theorem criterion (R : Type u) [CommRing R] (κ : Cardinal.{u}) :
    AllSI R κ ↔ Solves R κ := ⟨AllSI.solves,Solves.all⟩

end
end QuotientBaer
