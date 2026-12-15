import PricedCover.Recovery

/-! A whole type in one nonzero fibre is covered by a bounded number
of translates of the stricter tile. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable {X Y : Type}

def fibre [DecidableEq Y] (X₀ : Finset X) (f : X → Y) (y : Y) :=
  X₀.filter fun x => f x = y

lemma split_fibres [DecidableEq Y] [Fintype Y] (X₀ : Finset X) (f : X → Y) :
    ∑ y, (fibre X₀ f y).card = X₀.card :=
  (card_eq_sum_card_fiberwise (s:=X₀) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm

lemma small_cosets [AddCommGroup X] [DecidableEq Y] [Fintype Y] (f : X → Y)
    (S B : Finset X) (h : ∀ y ∈ S, ∀ z ∈ S, f y = f z → y-z ∈ B) :
    S.card ≤ Fintype.card Y * B.card := by
  rw [←split_fibres S f]
  suffices ∀ y ∈ univ, (fibre S f y).card ≤ B.card by
    simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using sum_le_sum this
  intro y _
  by_cases ht : (fibre S f y).Nonempty
  · obtain ⟨z,hz⟩ := ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    apply card_le_card_of_injOn (fun x => x-z)
    · intro x hx
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hx
      exact h x h₃ z h₁ (h₄.trans h₂.symm)
    exact fun _ _ _ _ e => sub_left_inj.mp e
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
  exact Nat.zero_le _

variable [NeZero p] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {Q : ℕ} (c : (I → V) → ℕ)

abbrev Range (p m Q : ℕ) (I V : Type) := Tags p m I (V × Fin Q) → Cyc p m

def stratum (p m Q : ℕ) [NeZero p] (a : I → V → ℕ) :=
  (univ : Finset (Point p m Q I V)).filter fun x => Gauge a x

lemma fibre_bound [NeZero Q] (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (a : I → V → ℕ) (ha : ∀ i v, a i v ≤ m) (t : Range p m Q I V) :
    (fibre (stratum p m Q a) (tensor (blow Q c)) t).card ≤
      Fintype.card (Data p m I V) * (tiles p m Q (cap c a)).card := by
  let S := fibre (stratum p m Q a) (tensor (blow Q c)) t
  have aux (x : Point p m Q I V) (hx : x ∈ S) :
      Gauge a x ∧ tensor (blow Q c) x = t :=
    ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨gx,ex⟩ := aux x hx
    obtain ⟨u,pu⟩ := gx.pivots
    apply small_cosets (marks u)
    intro y hy z hz same
    obtain ⟨gy,ey⟩ := aux y hy
    obtain ⟨gz,ez⟩ := aux z hz
    exact recover hp hc ha pu gy gz (ex.trans ey.symm) (ey.trans ez.symm) same
  change S.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

lemma stratum_tile (hp : p.Prime) (a : I → V → ℕ) (ha : ∀ i v, a i v ≤ m) :
    stratum p m Q a ⊆ tiles p m Q a :=
  fun _ hx => Gauge.tile hp (mem_filter.mp hx).2 ha

end
end PricedCover
