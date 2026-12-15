import PricedCover.Coordinate

/-! Exact Pareto frontier for joint team labels, and the optimum product
of orders for either zero boxes or ordinary one-label slices. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

lemma zero_coord : coord p m (fun _ : V => 0) = ⊤ := by
  apply top_unique
  intro x _
  exact (coord_iff _ _).mpr fun _ => kill _

variable [Fintype I] [DecidableEq I] [Fintype V]
  {c : (I → V) → ℕ} {F : Family I}
  {K : I → Obs p m V} {L : Obs p m (I → V)} [NeZero p]

def Pays (F : Family I) (c : (I → V) → ℕ) (a : I → V → ℕ) (b : (I → V) → ℕ) :=
  ∀ e, c e ≤ gain F (fun i => a i (e i)) + b e

theorem pay_upper (hp : p.Prime) (hF : Valid F) (a : I → V → ℕ) (b : (I → V) → ℕ)
    (h : Pays F c a b) :
    Decodes (fun i => coord p m (a i)) (coord p m b) F (tensor c) := by
  refine ⟨I → V,inferInstance,edge c,edge_multi c,fun e => ?_,fun _ _ => rfl⟩
  obtain ⟨s,hs,eq⟩ := gain_achieved hF (fun i => a i (e i))
  refine ⟨s,hs,edge_kill hp c e s a b ?_⟩
  rw [←eq];exact h e

theorem pay_lower (hp : p.Prime) (hc : ∀ d, c d ≤ m)
    (h : Serves c K L (gain F)) :
    ∃ a b, Pays F c a b ∧ (∀ i, p^(∑ v, a i v) ≤ size (K i)) ∧
      p^(∑ e, b e) ≤ size L := by
  classical
  let a := fun i => price (K i) hp
  let t := fun e : I → V => gain F (fun i => a i (e i))
  let d := fun e => c e - t e
  refine ⟨a,d,fun e => ?_,fun i => price_cost (K i) hp,?_⟩
  · change c e ≤ t e + (c e - t e);omega
  let D := univ.filter (fun e => t e < c e)
  have eq : (∑ e, d e) = ∑ e : D, (c e - t e) := by
    rw [←sum_subset (subset_univ D) (by
      intro e _ he
      simp only [D,mem_filter,mem_univ,true_and,not_lt] at he
      exact Nat.sub_eq_zero_of_le he)]
    exact sum_subtype D (p:=fun e => e ∈ D) (fun _ => Iff.rfl) d
  rw [eq]
  exact tag_bound c K L D hp hc (gain F) h t (fun _ => rfl)
    (fun e => (mem_filter.mp e.property).2.le)

theorem lower (c : (I → V) → ℕ) (hp : p.Prime) (hc : ∀ d, c d ≤ m) (valid : Valid F)
    (K : I → Obs p m V) (L : Obs p m (I → V)) (h : Serves c K L (gain F)) :
    ∃ a, Covers F c a ∧ p^(cost a) ≤ volume K L := by
  obtain ⟨a,d,w,ia,ib⟩ := pay_lower hp hc h
  obtain ⟨b,hb,eb⟩ := augment c valid a d w
  refine ⟨b,hb,?_⟩
  rw [eb,pow_add]
  apply Nat.mul_le_mul _ ib
  unfold cost
  rw [←prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => ia i)

theorem pareto (hp : p.Prime) (hc : ∀ d, c d ≤ m) (hF : Valid F)
    (A : I → ℕ) (B : ℕ) :
    (∃ K : I → Obs p m V, ∃ L : Obs p m (I → V),
      Decodes K L F (tensor c) ∧ (∀ i, size (K i) ≤ A i) ∧ size L ≤ B) ↔
    ∃ a b, Pays F c a b ∧ (∀ i, p^(∑ v, a i v) ≤ A i) ∧ p^(∑ e, b e) ≤ B := by
  constructor
  · rintro ⟨K,L,h,hi,hz⟩
    obtain ⟨a,b,h,ia,ib⟩ := pay_lower hp hc (decoded_test c K L F h)
    exact ⟨a,b,h,fun i => (ia i).trans (hi i),ib.trans hz⟩
  · rintro ⟨a,b,h,hi,hz⟩
    exact ⟨_,_,pay_upper hp hF a b h,
      fun i => (coord_cost hp _).trans (hi i),(coord_cost hp _).trans hz⟩

theorem coord_volume (hp : p.Prime) (a : I → V → ℕ) :
    volume (fun i => coord p m (a i)) ⊤ ≤ p^(cost a) := by
  unfold volume cost
  rw [top_size,mul_one,←prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => coord_cost hp _)

theorem exact_team (hp : p.Prime) (hc : ∀ d, c d ≤ m) (hF : Valid F) (B : ℕ) :
    (∃ K : I → Obs p m V, ∃ L : Obs p m (I → V),
      Decodes K L F (tensor c) ∧ volume K L ≤ B) ↔
    ∃ a, Covers F c a ∧ p^(cost a) ≤ B := by
  constructor
  · rintro ⟨K,L,h,hv⟩
    obtain ⟨a,w,r⟩ := lower c hp hc hF K L (decoded_test c K L F h)
    exact ⟨a,w,r.trans hv⟩
  · rintro ⟨a,w,r⟩
    have a₀ := pay_upper (m:=m) hp hF a (fun _ => 0) (c:=c) (fun e => w e)
    rw [zero_coord] at a₀
    exact ⟨_,_,a₀,(coord_volume hp a).trans r⟩

end
end PricedCover
