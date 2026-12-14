import QuotientBaer.Regular
import QuotientBaer.Point

/-! A solution at a P-point spreads to one neighborhood for countably
many equations. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}

namespace Stalk

def pair (p : m.IsPrime) : (R × R) →ₛₗ[q p] S p × S p where
  toFun z := (q p z.1,q p z.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

lemma consistent (d : RegularPowers R) (p : m.IsPrime) (c : Consistent I U) :
    Consistent (Ideal.map (q p) I) (U.map (pair p)) := by
  rintro _ ⟨z,hz,rfl⟩ u
  obtain ⟨e,v,w⟩ := (nearby d p).mp (show q p z.1 ∈ _ from u)
  exact (nearby d p).mpr ⟨e,v,c _ (U.smul_mem e hz) w⟩

lemma spread (d : RegularPowers R) (p : m.IsPrime) (w : PPoint m)
    (h : Solves (S p) ℵ₀)
    (g : Size U ℵ₀) (c : Consistent I U) : ¬scaleSet I U ≤ m := by
  obtain ⟨t,k⟩ := h _ _ (image_size g (pair p)) (consistent d p c)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨z,rfl⟩ := cg_size g
  have j (i : ℕ) : q p ((z i).2-(z i).1*a) ∈ Ideal.map (q p) I := by
    rw [map_sub,map_mul]
    exact k (pair p (z i)) ⟨z i,subset_span (Set.mem_range_self _),rfl⟩
  choose e u l using fun i => (nearby d p).mp (j i)
  obtain ⟨r,v,b⟩ := w e u
  intro s
  apply v.1
  apply s
  apply read_list z (x := a)
  intro i
  have y := I.mul_mem_left r (l i)
  rw [←mul_assoc,mul_comm r,b] at y
  exact y

end Stalk
end
end QuotientBaer
