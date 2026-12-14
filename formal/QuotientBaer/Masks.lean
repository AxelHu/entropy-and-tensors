import QuotientBaer.Barriers

/-! Lift one binary pattern while imposing orthogonality, modulo the
original direct sum, to a countable family of earlier patterns. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


namespace Clash
open Filter Classical
variable {H : Ideal R} {X Y : Set R} {x y : R} {e : ℕ → R}


def base (e : ℕ → R) := Ideal.span (Set.range e)
def Mark (e : ℕ → R) (F : ℕ → Prop) (x : R) : Prop :=
  ∀ i, e i*x = if F i then e i else 0
def Sparse (e : ℕ → R) (F : ℕ → Prop) (y : R) : Prop :=
  ∃ s : Finset ℕ, ∀ i, F i → i ∉ s → e i*y = 0

variable {F G : ℕ → Prop}

lemma clip (p : Parcel e) (F : ℕ → Prop) (y : R) :
    ∃ z : R, (∀ i, F i → e i*z=0) ∧ (Sparse e F y → y-z ∈ base e) := by
  by_cases h : Sparse e F y
  · obtain ⟨s,w⟩ := h
    let t := ∑ i ∈ s, e i*y
    refine ⟨y-t,fun i hi => ?_,fun _ => ?_⟩
    · rw [mul_sub,sub_eq_zero]
      by_cases a : i ∈ s
      · unfold t
        rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i a]
        · rw [←mul_assoc,p.square]
        intro j _ g
        rw [←mul_assoc,p.disj _ _ g.symm,zero_mul]
      unfold t
      rw [w _ hi a,Finset.mul_sum,Finset.sum_eq_zero]
      intro j hj
      rw [←mul_assoc,p.disj _ _ (show i ≠ j from fun g => a (g ▸ hj)),zero_mul]
    rw [sub_sub_cancel]
    exact Submodule.sum_mem _ fun i _ => (base e).mul_mem_right y
      (Ideal.subset_span (Set.mem_range_self _))
  exact ⟨0,by simp,fun k => (h k).elim⟩

lemma extend (b : Baer R) (p : Parcel e) (F : ℕ → Prop)
    {J : Type*} [Countable J] (w : J → R) :
    ∃ t, Mark e F t ∧ ∀ j, Sparse e F (w j) → t*w j ∈ base e := by
  choose z a l using fun j => clip p F (w j)
  let X := e '' {i | F i}
  let Y := (e '' {i | ¬ F i}) ∪ Set.range z
  have sx : X.Countable := (Set.to_countable _).image e
  have sy : Y.Countable := ((Set.to_countable _).image e).union (Set.countable_range _)
  have h : ∀ x ∈ X, x*x=x ∧ ∀ y ∈ Y, x*y=0 := by
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨p.square i,?_⟩
    rintro _ (⟨j,hj,rfl⟩|⟨j,rfl⟩)
    · exact p.disj _ _ (fun u => hj (u ▸ hi))
    exact a j i hi
  obtain ⟨t,u,v⟩ := separate b sx sy h
  refine ⟨t,fun i => ?_,fun j x => ?_⟩
  · by_cases i' : F i
    · rw [if_pos i'];exact u _ ⟨i,i',rfl⟩
    rw [if_neg i'];exact v _ (.inl ⟨i,i',rfl⟩)
  have y := (base e).mul_mem_left t (l _ x)
  rw [mul_sub,mul_comm t (z j),v _ (.inr (Set.mem_range_self j)),sub_zero] at y
  exact y

lemma inner (b : Baer R) (p : Parcel e) (h : Mark e F x) :
    ∃ t, Mark e F t ∧ (1-x)*t ∈ base e := by
  obtain ⟨t,u,v⟩ := extend b p F (fun _ : Unit => 1-x)
  refine ⟨t,u,?_⟩
  rw [mul_comm]
  apply v ()
  refine ⟨∅,fun i hi _ => ?_⟩
  rw [mul_sub,mul_one,h,if_pos hi,sub_self]

end Clash
end
end QuotientBaer
