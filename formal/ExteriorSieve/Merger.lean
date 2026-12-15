import ExteriorSieve.Incidence

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}


variable {A B D : Submodule K V}

lemma meet_strips :
    strip A (h+1) ⊓ strip B (h+1) = strip (A ⊔ B) (h+1) :=
  le_antisymm (fun _ h => in_strip.mpr (sup_le (in_strip.mp h.1) (in_strip.mp h.2)))
    (le_inf (narrower le_sup_left) (narrower le_sup_right))

def wedgeSection (A B D : Submodule K V) (h : ℕ) :=
  strip A (h+1) ⊓ (strip B (h+1) ⊔ strip D (h+1))

lemma read_mem (f : wedgeSection A B D (h+1)) (d : D) :
    (f.val.curryLeft d.val) ∈ strip (A ⊔ B) (h+1) := by
  rw [←meet_strips]
  refine ⟨factor f.property.1 _,?_⟩
  obtain ⟨b,hb,z,hz,e⟩ := Submodule.mem_sup.mp f.property.2
  rw [←e,AlternatingMap.curryLeft_add,LinearMap.add_apply,
    LinearMap.mem_ker.mp (in_strip.mp hz d.property),add_zero]
  exact factor hb _

def readPart (j : W →ₗ[K] D) (h : ℕ) :
    wedgeSection A B D (h+1) →ₗ[K] (W →ₗ[K] strip (A ⊔ B) (h+1)) where
  toFun f := ((f.val.curryLeft.comp D.subtype).comp j).codRestrict _
    (fun w => read_mem f (j w))
  map_add' f g := by
    ext1 x
    apply Subtype.ext
    change (f.val+g.val).curryLeft _ = _
    rw [AlternatingMap.curryLeft_add];rfl
  map_smul' a f := by
    ext1 x
    apply Subtype.ext
    change (a • f.val).curryLeft _ = _
    rw [AlternatingMap.curryLeft_smul];rfl

variable [FiniteDimensional K V]

lemma map_dim [FiniteDimensional K W] {Y : Type} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] (f : V →ₗ[K] (W →ₗ[K] Y)) :
    finrank K V ≤ finrank K W * finrank K Y + finrank K f.ker := by
  have a := Submodule.finrank_le f.range
  rw [finrank_linearMap] at a
  exact f.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add_right a _)

lemma projection_bound (A B D : Submodule K V) (h : ℕ) :
    finrank K (wedgeSection A B D (h+1)) ≤
      cod A*(cod (A ⊔ B)).choose (h+1) + (cod (A ⊔ D)).choose (h+2) := by
  let p := A.mkQ.comp D.subtype
  obtain ⟨j,hj⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  let E := wedgeSection A B D (h+1)
  let f := readPart (A := A) (B := B) j h
  haveI : FiniteDimensional K p.range := by infer_instance
  haveI : FiniteDimensional K (strip (A ⊔ B) (h+1)) := by infer_instance
  haveI : FiniteDimensional K E := by infer_instance

  have sub : f.ker.map E.subtype ≤ strip (A ⊔ D) (h+2) := by
    rintro _ ⟨x,hx,rfl⟩
    apply in_strip.mpr
    refine sup_le (in_strip.mp x.property.1) ?_
    intro v hv
    let u : D := ⟨v,hv⟩
    let w := p.rangeRestrict u
    have e : p (j w) = p u := congrArg Subtype.val (DFunLike.congr_fun hj w)
    have z : v - (j w).val ∈ A := by
      apply (show A.mkQ (v - (j w).val) = 0 → v - (j w).val ∈ A from (Submodule.Quotient.mk_eq_zero A).mp)
      rw [map_sub]
      exact sub_eq_zero.mpr e.symm
    have y : x.val.curryLeft (j w).val = 0 :=
      congrArg Subtype.val (DFunLike.congr_fun (LinearMap.mem_ker.mp hx) w)
    have b := LinearMap.mem_ker.mp (in_strip.mp x.property.1 z)
    rw [map_sub,y,sub_zero] at b
    exact b
  have b := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq,rank_strip] at b
  have e := map_dim (V := E) (W := p.range) (Y := strip (A ⊔ B) (h+1)) f
  rw [rank_strip] at e
  exact e.trans (add_le_add (Nat.mul_le_mul_right _ (Submodule.finrank_le p.range)) b)

lemma rank_swap (P Q R : Submodule K V) :
    finrank K ↥(R ⊓ (P ⊔ Q)) + finrank K ↥(P ⊓ Q) =
      finrank K ↥(P ⊓ (Q ⊔ R)) + finrank K ↥(Q ⊓ R) := by
  have x := R.finrank_sup_add_finrank_inf_eq (P ⊔ Q)
  rw [sup_comm R,sup_assoc] at x
  have a := P.finrank_sup_add_finrank_inf_eq Q
  have b := Q.finrank_sup_add_finrank_inf_eq R
  have c := P.finrank_sup_add_finrank_inf_eq (Q ⊔ R)
  omega

/-- Cost of localizing to a new site after a merger at overlap h+1 in degree h+2.
A derivative on the annihilator of the new site need not vanish separately,
but the derivative discrepancy lives in a one-dimensional space. -/
theorem merger (A B D : Submodule K V) (ab : cod (A ⊔ B) = h+1) :
    finrank K ↥(strip D (h+2) ⊓ (strip A (h+2) ⊔ strip B (h+2))) ≤
      cod A + (cod (A ⊔ D)).choose (h+2) + (cod (B ⊔ D)).choose (h+2) := by
  have e := projection_bound A B D h
  rw [ab,Nat.choose_self,mul_one] at e
  unfold wedgeSection at e
  change finrank K ↥(strip A (h+2) ⊓ (strip B (h+2) ⊔ strip D (h+2))) ≤
    cod A + (cod (A ⊔ D)).choose (h+2) at e
  have t := rank_swap (strip A (h+2)) (strip B (h+2)) (strip D (h+2))
  rw [meet_strips (A := B) (B := D), rank_strip (B ⊔ D)] at t
  omega

end ExteriorSieve
end
