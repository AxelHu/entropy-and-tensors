import QuotientBaer.Bridge

/-! Countability of the kernel is independent of the choice of free
presentation. Killing one element preserves countable presentability. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}

variable {X A : Type u} [AddCommGroup X] [Module R X] [AddCommGroup A] [Module R A]

lemma small_relations [Module.Projective R X] [Module.Finite R X]
    (c : CP R A) (f : X →ₗ[R] A) (s : Function.Surjective f) : CG f.ker := by
  obtain ⟨g,hg,k⟩ := c
  obtain ⟨h,l⟩ := Module.projective_lifting_property g f hg
  obtain ⟨j,d⟩ := Module.projective_lifting_property f g s
  let E : X →ₗ[R] X := LinearMap.id - j.comp h
  have z (x : X) : g (h x) = f x := DFunLike.congr_fun l x
  have t (x) : f (j x) = g x := DFunLike.congr_fun d x
  have r : f.ker = (⊤ : Submodule R X).map E ⊔ g.ker.map j := by
    ext x
    rw [Submodule.mem_sup]
    constructor
    · intro hx
      have a : g (h x) = 0 := (z x).trans hx
      exact ⟨E x,⟨x,trivial,rfl⟩,j (h x),⟨h x,a,rfl⟩,sub_add_cancel _ _⟩
    rintro ⟨_,⟨y,_,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
    change f ((y-j (h y))+j w) = 0
    rw [map_add,map_sub,t,t,z,sub_self,zero_add]
    exact hw
  rw [r]
  exact ((cg_size size_top).map E).sup (k.map j)

lemma kill_one (c : CP R A) (v : A) : CP R (A ⧸ (R ∙ v)) := by
  obtain ⟨g,hg,k⟩ := c
  let p := (R ∙ v).mkQ
  obtain ⟨w,rfl⟩ := hg v
  refine ⟨p.comp g,(R ∙ g w).mkQ_surjective.comp hg,?_⟩
  have q : (p.comp g).ker = g.ker ⊔ (R ∙ w) := by
    ext x
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.mem_comap,
      Submodule.mem_span_singleton,Submodule.mem_sup]
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨x-r • w,by rw [LinearMap.mem_ker,map_sub,map_smul,hr,sub_self],
        r • w,Submodule.mem_span_singleton.mpr ⟨r,rfl⟩,sub_add_cancel _ _⟩
    rintro ⟨y,hy,z,hz,rfl⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨r,by rw [map_add,show g y = 0 from hy,zero_add,map_smul]⟩
  rw [q];exact k.sup (cg_span (Set.countable_singleton _))

end
end QuotientBaer
