import CountableCorner.OneMore

/-! Extension by one generator, and sequential extension. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

variable {A : Type u} [AddCommGroup A] [Module R A] {x : A}

lemma cg_cyclic (x : A) : CG (R ∙ x) := cg_span (Set.countable_singleton x)

namespace RegularOn
variable (h : RegularOn e) (k : Paste R)
include h k

lemma extend (ex : e • x = x) (p : CP R A) (φ : A →ₗ.[R] (R ∙ x)) (d : CG φ.domain)
    (y : A) : ∃ ψ : A →ₗ.[R] (R ∙ x), φ ≤ ψ ∧ CG ψ.domain ∧ y ∈ ψ.domain := by
  let I := overlap φ.domain (e • y)
  let L : I →ₗ[R] φ.domain :=
    ((LinearMap.toSpanSingleton R A (e • y)).comp I.subtype).codRestrict φ.domain
      (fun r => r.property)
  obtain ⟨v,hv⟩ := h.match_scalar k ex (h.overlap_cg p d y) (φ.toFun.comp L)
  have f (r : R) (u : r • y ∈ φ.domain) : φ ⟨r • y,u⟩ = r • v := by
    have ir : r ∈ I := by
      change r • e • y ∈ φ.domain
      rw [smul_comm];exact smul_mem _ _ u
    have t : L ⟨r,ir⟩ = e • (⟨r • y,u⟩ : φ.domain) :=
      Subtype.ext (show r • e • y = e • r • y from smul_comm _ _ _)
    have a : φ (L ⟨r,ir⟩) = r • v := hv ⟨r,ir⟩
    rwa [t,φ.map_smul,fixed_cyclic ex] at a
  have z (r : R) (u : r • y = 0) : r • v = 0 := by
    rw [← f r (by rw [u];exact zero_mem _), show (⟨r • y,_⟩ : φ.domain) = 0 from
      Subtype.ext u,φ.map_zero]
  let g := LinearPMap.mkSpanSingleton' y v z
  have a : ∀ (l : φ.domain) (w : g.domain), (l : A) = w → φ l = g w := by
    rintro ⟨l,hl⟩ ⟨w,hw⟩ eq
    change l = w at eq
    subst l
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp (show w ∈ R ∙ y from hw)
    exact (f r hl).trans (LinearPMap.mkSpanSingleton'_apply y v z r _).symm
  refine ⟨φ.sup g a,LinearPMap.left_le_sup _ _ _,?_⟩
  rw [LinearPMap.domain_sup]
  exact ⟨d.sup (cg_cyclic _),Submodule.mem_sup_right (mem_span_singleton_self y)⟩

end RegularOn
end
end CountableCorner
