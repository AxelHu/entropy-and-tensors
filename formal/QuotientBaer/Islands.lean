import QuotientBaer.Critical
import CountableCorner.Strict

/-! The same strict jump, and the first topological obstruction at the
countable stage. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


theorem strict (K : Type*) [Field K] :
    AllSI (ℕ → K) ℵ₀ ∧ ¬AllSI (ℕ → K) ℵ₁ := by
  obtain ⟨h,n⟩ := CountableCorner.strict K
  exact ⟨from_countable h,fun t => n ((transfer _).mpr ⟨h,t⟩)⟩

open Filter
lemma Solves.islands (h : Solves R ℵ₀) : (Bad R).Finite := by
  have d := h.powers le_rfl
  by_contra k
  obtain ⟨e,w,u⟩ := disjoint _ d k
  choose m hm j n using (fun i => show ∃ m : Ideal R, m.IsMaximal ∧ ¬FieldAt m ∧ e i ∉ m from u i)
  choose a ea sq ne using fun i => nilspot d (hm i).isPrime (j i) ⟨n i,w.square i⟩
  obtain ⟨x,l⟩ := h.paste e w a
  have t (i) : e i*x = a i := (l i).trans (ea i)
  have b : Dust.silent a ≠ ⊤ := by
    intro r
    have g : ∀ᶠ i in atTop, (1:R)*a i = 0 :=
      (show (1:R) ∈ Dust.silent a by rw [r];trivial)
    obtain ⟨i,q⟩ := g.exists
    exact ne i (by simpa using q)
  obtain ⟨M,hM,c⟩ := Ideal.exists_le_maximal _ b
  have ex : x ∈ M := by
    apply c
    exact Eventually.of_forall fun i => by
      rw [←ea i,←mul_assoc,mul_comm x,t,sq]
  have bad : ¬FieldAt M := by
    intro z
    obtain ⟨r,nr,p⟩ := z x ex
    apply nr
    apply c
    exact Eventually.of_forall fun i => by rw [←t,mul_left_comm,p,mul_zero]
  have pr : PPoint M := point hM d (fun a e =>
    h.plane le_rfl _ (point_size a e)) bad
  have off (i) : Off M (1-e i) := by
    have eM : e i ∈ M := by
      apply c
      exact (eventually_gt_atTop i).mono fun n g => by
        rw [←ea n,←mul_assoc,w.disj _ _ g.ne,zero_mul]
    exact ⟨minus hM.isPrime eM,by rw [mul_sub,mul_one,sub_mul,one_mul,w.square,sub_self,sub_zero]⟩
  obtain ⟨r,nr,p⟩ := pr _ off
  apply nr.1
  apply c
  exact Eventually.of_forall fun i => by
    have y := p i
    rw [sub_mul,one_mul,sub_eq_self] at y
    rw [←ea i,←mul_assoc,mul_comm r,y,zero_mul]

lemma Solves.baer (h : Solves R ℵ₀) : Baer R := by
  rintro U ⟨c,rfl⟩ g
  obtain ⟨t,v⟩ := h ⊥ _ (size_range _ c) (fun _ u z => g _ u z)
  exact ⟨t,fun z hz => (sub_eq_zero.mp (v z hz)).symm⟩

#print axioms strict
#print axioms Solves.islands
end
end QuotientBaer
