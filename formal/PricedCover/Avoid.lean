import PricedCover.Count

/-! Randomize the tag instead of treating it as a variable. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

lemma avoid_large_index {J X : Type} [Finite J] [AddCommGroup X] [Finite X]
    (L : J → Submodule ℤ X) :
    ∃ x : X, ∀ j, x ∈ L j → Nat.card (X ⧸ L j) ≤ Nat.card J := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite J
  let D := univ.filter fun j => Nat.card J < Nat.card (X ⧸ L j)
  let A := fun j => (L j : Set X).toFinset
  by_contra! n
  have e : univ = D.biUnion A := by
    symm;apply eq_univ_of_forall
    intro x
    obtain ⟨j,hj,gt⟩ := n x
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,gt⟩,by simpa [A] using hj⟩
  have dn : D.Nonempty := by
    obtain ⟨j,_,gt⟩ := n 0
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,gt⟩⟩
  have ub : Nat.card X ≤ ∑ j ∈ D, (A j).card := by
    rw [Nat.card_eq_fintype_card,←card_univ,e]
    exact card_biUnion_le
  have bad (j : J) (h : j ∈ D) : Nat.card J * (A j).card < Nat.card X := by
    have q := (mem_filter.mp h).2
    have e₀ : Nat.card X = Nat.card (X ⧸ L j) * Nat.card (L j) :=
      (L j).toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    have z : (A j).card = Nat.card (L j) := by
      simp [A,Nat.card_eq_fintype_card]
    rw [z,e₀]
    exact Nat.mul_lt_mul_of_pos_right q Nat.card_pos
  have t := sum_lt_sum_of_nonempty dn bad
  rw [←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at t
  have dj : D.card ≤ Nat.card J := by
    rw [Nat.card_eq_fintype_card];exact card_le_univ _
  exact not_lt.mpr ((Nat.mul_le_mul_right _ dj).trans (Nat.mul_le_mul_left _ ub)) t

variable [Fintype I] [DecidableEq I] [Fintype V]
  (c : (I → V) → ℕ) (K : I → Obs p m V) (F : Family I)

def exceptional : Obs p m (I → V) where
  carrier := {z | ∀ (x : Data p m I V) (t : I → ℕ), (∀ i, p^(t i) • x i ∈ K i) →
    p^(gain F t) • tensor c x z = 0}
  zero_mem' := by intro x t _; simp [tensor,edge]
  add_mem' := by
    intro z w hz hw x t hx
    rw [(tensor_multi c).tag,smul_add,hz x t hx,hw x t hx,zero_add]
  smul_mem' := by
    intro b z hz x t hx
    let a := AddMonoidHom.mk' (fun w => tensor c x w) ((tensor_multi c).tag x)
    change p^(gain F t) • a (b • z) = 0
    rw [map_zsmul,smul_comm]
    change b • (p^(gain F t) • tensor c x z) = 0
    rw [hz x t hx,smul_zero]

lemma exceptional_test : Serves c K (exceptional c K F) (gain F) :=
  fun x t hx _ hz => hz x t hx

def Realizes (K : I → Obs p m V) (F : Family I) (T : Data p m I V → Cyc p m) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : J → Data p m I V → Cyc p m),
    (∀ j, DataMulti (A j)) ∧
    (∀ j, ∃ s ∈ F, ∀ x, (∀ i ∈ s, x i ∈ K i) → A j x = 0) ∧
    ∀ x, T x = ∑ j, A j x

def fixed (z : Tags p m I V) (x : Data p m I V) := tensor c x z

lemma in_exceptional (z : Tags p m I V) (h : Realizes K F (fixed c z)) :
    z ∈ exceptional c K F := by
  obtain ⟨J,f,A,ha,hv,eq⟩ := h
  intro x t hx
  change p^(gain F t) • fixed c z x = 0
  rw [eq x,smul_sum]
  apply sum_eq_zero
  intro j _
  obtain ⟨s,hs,v⟩ := hv j
  apply scale_zero (le_sup (f:=fun a => ∑ i ∈ a, t i) hs)
  rw [←data_scale (ha j) s t x]
  exact v _ (by intro i hi;simpa [localScale,hi] using hx i)

variable [NeZero p]

lemma generic_obstruction (hp : p.Prime) (hc : ∀ d, c d ≤ m) :
    ∃ z : Tags p m I V, ∀ G : Family I, ∀ K : I → Obs p m V,
    Realizes K G (fixed c z) →
    ∃ a b, Pays G c a b ∧ (∀ i, p^(∑ v, a i v) ≤ size (K i)) ∧
      p^(∑ e, b e) ≤ Nat.card (Family I) * p^(Fintype.card I * p * (m * Fintype.card V)^2) := by
  obtain ⟨z,hz⟩ := avoid_large_index
    (fun j : Family I × (I → Obs p m V) => exceptional c j.2 j.1)
  refine ⟨z,fun G K h => ?_⟩
  obtain ⟨a,b,ok,lo,hi⟩ := pay_lower hp hc (exceptional_test c K G)
  have q := hz (G,K) (in_exceptional c K G z h)
  rw [Nat.card_prod] at q
  exact ⟨a,b,ok,lo,hi.trans (q.trans (Nat.mul_le_mul_left _ (count_all I V p m)))⟩

end
end PricedCover
