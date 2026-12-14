import QuotientBaer.Characterization
import LayerCriterion.FiniteType
import CountableCorner.Complete

/-! On a chain ring with nilpotent nonunits, the countable spherical test
suffices for arbitrarily many relations, with finitely many generators. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


lemma profile_full (h : ∀ κ : Cardinal.{u}, Solves R κ) : Profile.Test R := by
  intro m hm U
  have v : Size U (#(R × R)) := ⟨(U : Set (R × R)),mk_set_le _,span_eq _⟩
  exact (h (max ℵ₀ (#(R × R)))).plane (le_max_left ..) U
    (lower v (le_max_right ..)) m hm

lemma Chain.profile (l : Chain R) (s : Spherical R) : Profile.Test R := by
  have j : (Gap.Maxs R).Subsingleton := by
    intro I hI J hJ
    rcases l.compare I J with t|t
    · exact hI.1.eq_of_le hJ.1.ne_top t
    exact (hJ.1.eq_of_le hI.1.ne_top t).symm
  exact profile_full ((l.solve s).unrestricted j.finite)

namespace Stalk
variable {p : m.IsPrime} {ι : Type u}

lemma nonunit (p : m.IsPrime) : (1 : S p) ≠ 0 := by
  intro n
  have v : q p 1 = q p 0 := by rw [map_one,map_zero];exact n
  obtain ⟨u,e,h⟩ := equal.mp v
  simp at h
  exact e (h.symm ▸ m.zero_mem)

lemma over (p : m.IsPrime) (d : RegularPowers R) {J : Ideal (S p)}
    (hJ : J.IsPrime) {x : R} (h : x ∈ m) : q p x ∈ J := by
  obtain ⟨e,w,n,t⟩ := kill_pow d p h
  apply hJ.mem_of_pow_mem (n := n)
  have y : (q p x)^n = 0 := by
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨e,w.1,t⟩
  rw [y];exact J.zero_mem

def vec (p : m.IsPrime) : (ι → R) →ₛₗ[q p] (ι → S p) where
  toFun z i := q p (z i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_mul _ _ _

lemma onto_vec (p : m.IsPrime) : Function.Surjective (vec (ι := ι) p) := by
  intro z
  choose x hx using fun i => Ideal.Quotient.mk_surjective (z i)
  exact ⟨x,funext hx⟩

variable [Fintype ι]

lemma form (p : m.IsPrime) (l : (ι → S p) →ₗ[S p] S p) :
    ∃ L : (ι → R) →ₗ[R] R, ∀ x, q p (L x) = l (vec p x) := by
  classical
  choose b hb using fun i : ι => Ideal.Quotient.mk_surjective (l (Pi.single i 1))
  refine ⟨Fintype.linearCombination R b,fun x => ?_⟩
  have a : vec p x = ∑ i, q p (x i) • (Pi.single i 1 : ι → S p) := by
    funext j
    simp [vec,Finset.sum_apply,Pi.single_apply]
  rw [a,map_sum,Fintype.linearCombination_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul,map_mul,map_smul,smul_eq_mul];rw [hb]

end Stalk
end
end QuotientBaer
