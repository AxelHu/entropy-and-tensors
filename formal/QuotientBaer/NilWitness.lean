import QuotientBaer.Principal
import QuotientBaer.Corona

/-! The only extra countable quotient test needed beyond principal
injectivity of all quotients is modulo a countably generated square-zero
ideal. In the upper test a direct sum of idempotent ideals suffices. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)}


namespace Clash
open Filter Classical
variable {H : Ideal R} {X Y : Set R} {x y : R} {e : ℕ → R}


lemma nil_loss {a : ℕ → R} (h : CountablySelfInjective R) (p : Parcel e)
    (u : ∀ i, e i*a i=a i) (n : ∀ i, a i ≠ 0)
    (sq : ∀ i, a i*a i=0) :
    (∀ i j, a i*a j=0) ∧ ¬SI (R ⧸ base a) ℵ₀ := by
  have z (i j : ℕ) : a i*a j=0 := by
    by_cases t : i=j
    · subst j;exact sq _
    rw [←u i,←u j,mul_mul_mul_comm,p.disj _ _ t,zero_mul]
  refine ⟨z,?_⟩
  intro q
  obtain ⟨x,k⟩ := (baer_iff.mpr h).paste _ p a
  have v : Set.range e ⊆ inside (base a) {x} := by
    rintro _ ⟨i,rfl⟩
    refine ⟨e i,?_,by rw [sub_mul,one_mul,p.square,sub_self];exact Submodule.zero_mem _⟩
    rintro _ rfl
    rw [k,u]
    exact Ideal.subset_span (Set.mem_range_self _)
  have c : Size (rows (Set.range e) {x}) ℵ₀ :=
    size_of_countable _ (((Set.countable_range _).image _).union
      ((Set.countable_singleton _).image _))
  obtain ⟨t,g⟩ := q.solve_at c (consistent v)
  have l : base a ≤ base e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [←u]
    exact (base e).mul_mem_right _ (Ideal.subset_span (Set.mem_range_self _))
  have y : 0-x*t ∈ base a := g (x,0) (subset_span (.inr ⟨x,rfl,rfl⟩))
  rw [zero_sub,Submodule.neg_mem_iff] at y
  obtain ⟨i,b⟩ := (gone p (l y)).exists
  rw [←mul_assoc,k,u] at b
  have ann (r : R) (hr : r ∈ base a) : r*a i=0 := by
    induction hr using Submodule.span_induction with
    | mem _ j => obtain ⟨j,rfl⟩ := j;exact z _ _
    | zero => simp
    | add y w _ _ f g => rw [add_mul,f,g,zero_add]
    | smul s y _ f => rw [smul_eq_mul,mul_assoc,f,mul_zero]
  have f : e i-e i*t ∈ base a := g (e i,e i) (subset_span (.inl ⟨_,Set.mem_range_self _,rfl⟩))
  have j := ann _ f
  rw [sub_mul,mul_right_comm,u,b,sub_zero] at j
  exact n i j

end Clash

def SquareTest (R : Type u) [CommRing R] :=
  ∀ a : ℕ → R, (∀ i j, a i*a j=0) → SI (R ⧸ Clash.base a) ℵ₀

def IdempotentTest (R : Type u) [CommRing R] :=
  ∀ e : ℕ → R, Parcel e → SI (R ⧸ Clash.base e) ℵ₁

lemma zero_test (k : ℵ₀ ≤ κ) (h : SI (R ⧸ Clash.base (fun _ => (0:R))) κ) :
    CountablySelfInjective R := by
  have z : Clash.base (fun _ => (0:R)) = ⊥ := by simp [Clash.base]
  rw [z] at h
  apply baer_iff.mp
  rintro U ⟨x,rfl⟩ g
  obtain ⟨t,m⟩ := h.solve_at (lower (size_range _ x) k) (fun z hz q => g z hz q)
  exact ⟨t,fun z hz => (sub_eq_zero.mp (m z hz)).symm⟩

theorem square (R : Type u) [CommRing R] :
    AllSI R ℵ₀ ↔ AllSI R 1 ∧ SquareTest R := by
  rw [principal]
  refine ⟨fun h => ⟨⟨((characterize R).mp h).2.1,((characterize R).mp h).2.2.1⟩,
    fun _ _ => h _⟩,?_⟩
  rintro ⟨⟨d,l⟩,k⟩
  have j := zero_test le_rfl (k _ (by simp))
  refine (characterize R).mpr ⟨j,d,l,?_⟩
  by_contra n
  obtain ⟨e,w,u⟩ := disjoint _ d n
  choose m hm g z using fun i => show ∃ m : Ideal R, m.IsMaximal ∧ ¬FieldAt m ∧
    e i ∉ m from u i
  choose a y s t using fun i => nilspot d (hm i).isPrime (g i) ⟨z i,w.square i⟩
  obtain ⟨c,b⟩ := Clash.nil_loss j w y t s
  exact b (k _ c)

theorem idempotent (R : Type u) [CommRing R] :
    Universal R ↔ AllSI R 1 ∧ IdempotentTest R := by
  rw [principal]
  refine ⟨fun h => ⟨⟨((higher R).mp h).2.1,((higher R).mp h).2.2.1⟩,
    fun _ _ => (universal R).mpr h _⟩,?_⟩
  rintro ⟨⟨d,l⟩,k⟩
  have j := zero_test aleph0_lt_aleph_one.le (k _ ⟨by simp,by simp⟩)
  refine (higher R).mpr ⟨j,d,l,?_⟩
  by_contra n
  obtain ⟨e,w,u⟩ := disjoint _ d n
  apply Clash.corona j w _ (k _ w)
  intro i z
  obtain ⟨m,_,_,t⟩ := u i
  exact t (by rw [z];exact m.zero_mem)

#print axioms square
#print axioms idempotent
end
end QuotientBaer
