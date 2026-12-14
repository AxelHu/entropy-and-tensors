import PowerCover.Bound

/-! A chain of d power laws gives a derived-length bound d+1. -/
namespace PowerCover
open Subgroup

variable {G : Type*} [Group G]

theorem derived_shift (G : Type*) [Group G] (n : ℕ) :
    (derivedSeries (commutator G) n).map (commutator G).subtype =
      derivedSeries G (n+1) := by
  induction n with
  | zero => rw [derivedSeries_zero, ← MonoidHom.range_eq_map,range_subtype,derivedSeries_one]
  | succ n ih => rw [derivedSeries_succ,map_commutator,ih]; rfl

theorem depth {s : List ℕ} (h : Laws s G) : derivedSeries G (s.length+1) = ⊥ := by
  induction s generalizing G with
  | nil =>
    letI : CommGroup G := { (inferInstance : Group G) with
      mul_comm := fun x y => h x y }
    exact le_bot_iff.mp (Abelianization.commutator_subset_ker (MonoidHom.id G))
  | cons e s ih =>
    let f := step h
    have le : commutator G ≤ f.ker := by
      apply commutator_le.mpr
      intro a _ b _
      rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
      exact (h a b).2.1
    let i := inclusion le
    have h' : Laws s (commutator G) := pull i (inclusion_injective le) (kernel h)
    rw [List.length_cons, ← derived_shift G, ih h',Subgroup.map_bot]

theorem descend {d : ℕ} (h : derivedSeries G (d+1) = ⊥) :
    derivedSeries (Abelianization.of (G:=G)).ker d = ⊥ := by
  rw [Abelianization.ker_of]
  rw [← derived_shift G d, Subgroup.map_eq_bot_iff,
    (commutator G).subtype.ker_eq_bot_iff.mpr (commutator G).subtype_injective] at h
  exact le_bot_iff.mp h

theorem first (h : derivedSeries G 1 = ⊥) : Laws [] G := by
  have eq := (commutator_eq_bot_iff_center_eq_top G).mp h
  exact fun x y => ClassThree.toCenter
    (show x ∈ center G by rw [eq]; exact mem_top _) y

end PowerCover
