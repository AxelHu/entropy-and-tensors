import BilinearMoments.Runners

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


namespace Lines
variable {A : Lines ι l} (T : A.Race j) (U : A.Race v)

def Race.level (T : A.Race j) : ℕ := (A.line j T.first).toNat

def Race.gap (T : A.Race j) : ℕ := (A.line j T.first - A.line j T.next).toNat

lemma Race.level_eq (T : A.Race j) :
    (T.level : ℤ) = A.line j T.first := by
  obtain ⟨i,hi⟩ := A.base
  have h := T.winner i
  rw [line,hi] at h
  simp only [Nat.cast_zero,mul_zero,sub_zero] at h
  exact Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans h)

lemma Race.gap_eq (T : A.Race j) :
    (T.gap : ℤ) = A.line j T.first - A.line j T.next :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (T.winner _))

lemma Race.same (T : A.Race j) (U : A.Race v)
    (ha : A.width T.first = A.width U.first)
    (hb : A.width T.next = A.width U.next) :
    A.size T.first = A.size U.first ∧ A.size T.next = A.size U.next := by
  have h1 := T.winner U.first
  have h2 := U.winner T.first
  have h3 := T.runner U.next (by
    intro h
    have hh := T.different
    rw [hb,h] at hh
    exact hh rfl)
  have h4 := U.runner T.next (by
    intro h
    have hh := U.different
    rw [←hb,h] at hh
    exact hh rfl)
  unfold line at h1 h2 h3 h4
  rw [ha] at h1 h2
  rw [hb] at h3 h4
  omega

lemma Race.recognize (T : A.Race j) (U : A.Race v)
    (ha : A.width T.first = A.width U.first)
    (hb : A.width T.next = A.width U.next) (he : T.gap = U.gap) : j = v := by
  obtain ⟨h1,h2⟩ := T.same U ha hb
  have h : (T.gap : ℤ) = U.gap := congrArg Nat.cast he
  rw [T.gap_eq,U.gap_eq] at h
  unfold line at h
  rw [h1,h2,ha,hb] at h
  have h3 : ((j:ℤ)-v)*((A.width U.first:ℤ)-A.width U.next)=0 := by
    linarith only [h]
  have := U.different
  exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (by omega)))

lemma gap_card (R : ∀ j, A.Race j) (S : Finset ℕ) (d : ℕ) :
    #{j ∈ S | (R j).gap = d} ≤ (l+1)^2 := by
  rw [sq,← card_range (l+1),← card_product]
  refine card_le_card_of_injOn (fun j => (A.width (R j).first,A.width (R j).next)) ?_ ?_
  · intro i _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (A.hi _)),
      mem_range.mpr (Nat.lt_succ_of_le (A.hi _))⟩
  intro i hi j hj he
  exact (R i).recognize (R j) (congrArg Prod.fst he) (congrArg Prod.snd he)
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
end Lines


end BilinearMoments
end
