import PowerCover.Marked

/-! The relative cover theorem: an abelian kernel stays abelian under full preimage. -/
namespace PowerCover
open RegularWreathProduct

variable {K H A T D : Type*} [Group K] [Group H] [Group A] [Group T] [CommGroup D]

lemma marked_quiet (F : H →* A) (q : A →* T)
    (i : H →* (q.comp F).ker ≀ᵣ T) (hi : Function.Injective i)
    (e : ∀ x, F x = 1 → (i x).right = 1 ∧ ∀ t, restrict F q ((i x).left t) = 1)
    (u : K →* (q.comp F).ker) (hu : Quiet ((restrict F q).comp u)) (g : D →* T) :
    Quiet (F.comp (left i ((wreath T u).comp (left (proj K T) g)))) := by
  let m := (wreath T u).comp (left (proj K T) g)
  let G := fiber i m
  let b (x : G) := x.val.2.val.1
  have low (x : G) (hx : F x.val.1 = 1) :
      (b x).right = 1 ∧ ∀ t, ((restrict F q).comp u) ((b x).left t) = 1 := by
    obtain ⟨a,c⟩ := e x.val.1 hx
    have h : i x.val.1 = m x.val.2 := x.property
    rw [h] at a c
    exact ⟨a,c⟩
  intro x y hx hy
  obtain ⟨a,c⟩ := low x hx
  obtain ⟨d,f⟩ := low y hy
  have eb : b x*b y = b y*b x := by
    apply RegularWreathProduct.ext
    · funext t
      simp only [mul_left,a,d,inv_one,one_mul,Pi.mul_apply]
      exact (hu _ _ (c t) (f t)).eq
    · simp [a,d]
  have eq : x.val.2 * y.val.2 = y.val.2 * x.val.2 :=
    Subtype.ext (Prod.ext eb (mul_comm x.val.2.val.2 y.val.2.val.2))
  refine Subtype.ext (Prod.ext (hi ?_) eq)
  change i (x.val.1 * y.val.1) = i (y.val.1 * x.val.1)
  rw [map_mul,map_mul,show i x.val.1 = m x.val.2 from x.property,
    show i y.val.1 = m y.val.2 from y.property,← map_mul,← map_mul,eq]

universe u
variable {B C : Type u} [Group B] [Finite B] [Group C] [Finite C]

theorem relative {d : ℕ} (h : derivedSeries C d = ⊥)
    (F : B →* C) (onto : Function.Surjective F) (quiet : Quiet F) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (s : List ℕ) (π : G →* B),
      s.length = d ∧ Laws s G ∧ Function.Surjective π ∧ Quiet (F.comp π) := by
  classical
  induction d generalizing B C with
  | zero =>
    have e (a : C) : a = 1 := by
      have k : a ∈ derivedSeries C 0 := Subgroup.mem_top a
      rwa [h,Subgroup.mem_bot] at k
    exact ⟨B,inferInstance,inferInstance,[],MonoidHom.id B,rfl,
      fun x y => quiet x y (e _) (e _),fun x => ⟨x,rfl⟩,quiet⟩
  | succ d ih =>
    let A := Abelianization C
    letI : Finite A := (inferInstance : Finite (C ⧸ commutator C))
    letI := Fintype.ofFinite A
    let q : C →* A := Abelianization.of
    have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
    obtain ⟨K,_,_,s,u,len,ok,hu,qu⟩ := ih (descend h) (restrict F q)
      (restrict_onto F q onto) (restrict_quiet F q quiet)
    obtain ⟨i,hi,e⟩ := marked_embed F q (hq.comp onto)
    obtain ⟨D,_,_,g,hg,l⟩ := thicken (proj K A) (base_laws ok)
    let m := (wreath A u).comp (left (proj K A) g)
    have hm : Function.Surjective m := (wreath_onto A hu).comp
      (left_surjective _ g hg)
    exact ⟨fiber i m, inferInstance, inferInstance, _, left i m, by simp [len],
      fiber_laws _ _ hi l, left_surjective _ _ hm, marked_quiet F q i hi e u qu g⟩

end PowerCover
