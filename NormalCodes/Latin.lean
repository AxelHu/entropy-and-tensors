import NormalCodes.Rectangle
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Multiplication tables and ordinary group-induced schemes

If mixed rows stay in a group multiplication table, both Cartesian
projections induce group endomorphisms. A decomposition of the table
forces an internal direct product, even under arbitrary relabelings.
-/

namespace NormalCodes.Sharing
variable {G : Type*} [Group G]
variable {A B C D E F : Type*}

/-- `s`, `a`, `b` are the coordinate changes for the secret, first
share and second share in the table `(xy,x,y)`. -/
def MultiplicationMix (s : G ≃ A × B) (a : G ≃ C × D) (b : G ≃ E × F) : Prop :=
  ∀ x y z t, mix s (x * y) (z * t) = mix a x z * mix b y t

theorem MultiplicationMix.direct {s : G ≃ A × B} {a : G ≃ C × D} {b : G ≃ E × F}
    [Nontrivial A] [Nontrivial B] (h : MultiplicationMix s a b) :
    ∃ L R : Subgroup G, L ≠ ⊥ ∧ R ≠ ⊥ ∧ Nonempty (G ≃* L × R) := by
  have ha (x y : G) : mix s x y = mix a x y := by simpa using h x 1 y 1
  have hb (x y : G) : mix s x y = mix b x y := by simpa using h 1 x 1 y
  let l : G →* G := {
    toFun := fun x => mix s x 1
    map_one' := mix_self _ _
    map_mul' := fun x y => by simpa only [one_mul,← ha,← hb] using h x y 1 1 }
  let r : G →* G := {
    toFun := fun y => mix s 1 y
    map_one' := mix_self _ _
    map_mul' := fun x y => by simpa only [one_mul,← ha,← hb] using h 1 1 x y }
  refine ⟨l.range,r.range,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := exists_ne (s 1).1
    intro he
    let u := s.symm (x,(s 1).2)
    have hm : l u ∈ l.range := ⟨u,rfl⟩
    rw [he, Subgroup.mem_bot] at hm
    change mix s u 1 = 1 at hm
    exact hx (by simpa [mix,u] using congrArg (fun y => (s y).1) hm)
  · obtain ⟨x,hx⟩ := exists_ne (s 1).2
    intro he
    let u := s.symm ((s 1).1,x)
    have hm : r u ∈ r.range := ⟨u,rfl⟩
    rw [he, Subgroup.mem_bot] at hm
    change mix s 1 u = 1 at hm
    exact hx (by simpa [mix,u] using congrArg (fun y => (s y).2) hm)
  let f := l.rangeRestrict.prod r.rangeRestrict
  refine ⟨MulEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y hxy
    have H₁ : mix s x 1 = mix s y 1 := congrArg (fun t => t.1.val) hxy
    have H₂ : mix s 1 x = mix s 1 y := congrArg (fun t => t.2.val) hxy
    apply s.injective
    apply Prod.ext
    · simpa [mix] using congrArg (fun z => (s z).1) H₁
    · simpa [mix] using congrArg (fun z => (s z).2) H₂
  · rintro ⟨⟨_,x,rfl⟩,⟨_,y,rfl⟩⟩
    refine ⟨mix s x y,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change mix s (mix s x y) 1 = mix s x 1
      simp [mix]
    · change mix s 1 (mix s x y) = mix s 1 y
      simp [mix]

private theorem prime_factors_six {m n : ℕ} (hm : m ≠ 1) (hn : n ≠ 1)
    (hmn : m * n = 6) : Nat.Prime m := by
  have hn' : n ≥ 2 := by
    rcases Nat.eq_zero_or_pos n with hn'|hn'
    · simp [hn'] at hmn
    · omega
  have h := Nat.mul_le_mul_left m hn'
  have hh : m = 2 ∨ m = 3 := by
    rcases Nat.eq_zero_or_pos m with hm'|hm'
    · simp [hm'] at hmn
    · omega
  rcases hh with rfl | rfl <;> decide

abbrev S₃ := Equiv.Perm (Fin 3)

theorem order_six : Nat.card S₃ = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

theorem no_six_product {s : S₃ ≃ A × B} {a : S₃ ≃ C × D} {b : S₃ ≃ E × F}
    [Nontrivial A] [Nontrivial B] (h : MultiplicationMix s a b) : False := by
  obtain ⟨L,R,hL,hR,⟨e⟩⟩ := h.direct
  have he : Nat.card L * Nat.card R = 6 := by
    rw [← Nat.card_prod, ← Nat.card_congr e.toEquiv, order_six]
  have hl := mt Subgroup.card_eq_one.mp hL
  have hr := mt Subgroup.card_eq_one.mp hR
  letI : Fact (Nat.card L).Prime := ⟨prime_factors_six hl hr he⟩
  letI : Fact (Nat.card R).Prime := ⟨prime_factors_six hr hl ((Nat.mul_comm ..).trans he)⟩
  haveI : IsCyclic L := isCyclic_of_prime_card (p := Nat.card L) rfl
  haveI : IsCyclic R := isCyclic_of_prime_card (p := Nat.card R) rfl
  letI : CommGroup L := IsCyclic.commGroup
  letI : CommGroup R := IsCyclic.commGroup
  have comm (x y : S₃) : x * y = y * x :=
    e.injective (by rw [map_mul,map_mul,mul_comm])
  let x : S₃ := Equiv.swap 0 1
  let y : S₃ := Equiv.swap 1 2
  have neq : (x * y) 0 ≠ (y * x) 0 := by decide
  exact neq (congrArg (fun z : S₃ => z 0) (comm x y))

/-- Uniform on (a,b): secret ab⁻¹ and shares a,b⁻¹. -/
def table (G : Type*) [Group G] (j : Fin 3) (x : G × G) : G :=
  if j = 0 then x.1 * x.2⁻¹ else if j = 1 then x.1 else x.2⁻¹

def both : Set (Set (Fin 3)) := {S | 1 ∈ S ∧ 2 ∈ S}

theorem table_perfect : Perfect 0 both (table G) := by
  intro S hS
  constructor
  · intro h x y hxy
    change x.1 * x.2⁻¹ = y.1 * y.2⁻¹
    exact congrArg₂ (· * ·) (hxy 1 h.1) (hxy 2 h.2)
  · intro h x y
    by_cases h₁ : (1 : Fin 3) ∈ S
    · have h₂ : (2 : Fin 3) ∉ S := fun h' => h ⟨h₁,h'⟩
      refine ⟨(y.1,(table G 0 x)⁻¹ * y.1),?_,?_⟩
      · change y.1 * ((table G 0 x)⁻¹ * y.1)⁻¹ = table G 0 x
        simp
      · intro j hj
        have h' : j = 1 := by
          have h0 : j ≠ 0 := fun he => hS (he ▸ hj)
          have h2 : j ≠ 2 := fun he => h₂ (he ▸ hj)
          omega
        subst j; rfl
    · refine ⟨(table G 0 x * y.2,y.2),?_,?_⟩
      · change table G 0 x * y.2 * y.2⁻¹ = table G 0 x
        simp
      · intro j hj
        have h' : j = 2 := by
          have h0 : j ≠ 0 := fun he => hS (he ▸ hj)
          have h1 : j ≠ 1 := fun he => h₁ (he ▸ hj)
          omega
        subst j; rfl

def diag (G : Type*) [Group G] : Subgroup (G × G) where
  carrier := {x | x.1 = x.2}
  one_mem' := rfl
  inv_mem' := fun h => congrArg Inv.inv h
  mul_mem' := fun h k => congrArg₂ (· * ·) h k

/-- The three partitions are coset partitions. The subgroups need not
all be normal. -/
theorem table_cosets (j : Fin 3) : ∃ H : Subgroup (G × G),
    ∀ x y, table G j x = table G j y ↔ x⁻¹ * y ∈ H := by
  by_cases h₀ : j = 0
  · subst j
    refine ⟨diag G,fun x y => ?_⟩
    change x.1 * x.2⁻¹ = y.1 * y.2⁻¹ ↔ x.1⁻¹ * y.1 = x.2⁻¹ * y.2
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul, eq_comm, inv_inv]
  by_cases h₁ : j = 1
  · subst j
    refine ⟨(MonoidHom.fst G G).ker,fun x y => ?_⟩
    change x.1 = y.1 ↔ x.1⁻¹ * y.1 = 1
    rw [inv_mul_eq_one]
  have ht : j = 2 := by omega
  subst j
  refine ⟨(MonoidHom.snd G G).ker,fun x y => ?_⟩
  change x.2⁻¹ = y.2⁻¹ ↔ x.2⁻¹ * y.2 = 1
  rw [inv_mul_eq_one,inv_inj]

/-- Negative answer to general group-induced decomposability (Question
6.5). Each coordinate has size six, but no nontrivial rectangle exists. -/
theorem not_rectangle : ¬Rectangle 0 (table S₃) := by
  rintro ⟨Y,Z,e,h₁,h₂,hcl⟩
  apply no_six_product (s := e 0) (a := e 1) (b := e 2)
  intro x y z t
  obtain ⟨u,hu⟩ := hcl (x,y⁻¹) (z,t⁻¹)
  rw [show mix (e 0) (x * y) (z * t) = u.1 * u.2⁻¹ by simpa [table] using (hu 0).symm]
  exact congrArg₂ (· * ·) (hu 1) (by simpa [table] using hu 2)

end NormalCodes.Sharing
