import CyclicCovers.Balanced
import CyclicCovers.Lifting
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

/-! Orbit averaging, invariant threshold covers and the sharp upper bound
for every part-preserving action of a finite group. -/
namespace CyclicCovers
open Finset
variable {I V G : Type*} [Fintype I] [Fintype V] [Fintype G] [Group G]

def Stable (ρ : I → G → Equiv.Perm V) (H : (I → V) → Prop) : Prop :=
  ∀ e, H e → ∀ g, H (fun i => ρ i g (e i))

def Fixed (ρ : I → G → Equiv.Perm V) (C : I → Finset V) : Prop :=
  ∀ i g v, v ∈ C i → ρ i g v ∈ C i

def Action (ρ : I → G → Equiv.Perm V) : Prop :=
  ∀ i g h v, ρ i (g*h) v = ρ i g (ρ i h v)

noncomputable def tally (ρ : I → G → Equiv.Perm V) (C : I → Finset V)
    (i : I) (v : V) : ℕ := by
  classical
  exact ∑ g, if ρ i g v ∈ C i then 1 else 0

variable {ρ : I → G → Equiv.Perm V} {C : I → Finset V}
  {H : (I → V) → Prop} {w : I → V → ℕ} {N : ℕ}

omit [Fintype I] [Fintype V] in
lemma tally_fixed (hr : Action ρ) (C : I → Finset V) (i : I) (h : G) (v : V) :
    tally ρ C i (ρ i h v) = tally ρ C i v := by
  classical
  unfold tally
  simp only [← hr i]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g => if ρ i g v ∈ C i then 1 else 0)

omit [Group G] in
lemma tally_cost (ρ : I → G → Equiv.Perm V) (C : I → Finset V) :
    ∑ i, ∑ v, tally ρ C i v = Fintype.card G * cost C := by
  classical
  rw [cost,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show ∑ v, tally ρ C i v = ∑ g, ∑ v, if ρ i g v ∈ C i then 1 else 0 by
    unfold tally; rw [sum_comm]]
  have e (g : G) : ∑ v, (if ρ i g v ∈ C i then 1 else 0 : ℕ) = (C i).card := by
    rw [Equiv.sum_comp (ρ i g) (fun v => if v ∈ C i then (1:ℕ) else 0)]
    simp
  simp only [e,sum_const,card_univ,smul_eq_mul]

omit [Fintype V] [Group G] in
lemma tally_hits (hs : Stable ρ H) (hc : Hits H C) (e : I → V) (he : H e) :
    Fintype.card G ≤ ∑ i, tally ρ C i (e i) := by
  classical
  unfold tally
  rw [sum_comm]
  change Fintype.card G ≤ ∑ g, ∑ i, if ρ i g (e i) ∈ C i then 1 else 0
  apply le_trans (b := ∑ _g : G, (1:ℕ)) (by simp)
  apply sum_le_sum
  intro g _
  obtain ⟨i,hi⟩ := hc _ (hs e he g)
  apply le_trans _ (single_le_sum (f := fun i => if ρ i g (e i) ∈ C i then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [hi]

def chooseAt (w : I → V → ℕ) (a : Vec I) (i : I) : Finset V :=
  univ.filter fun v => a i < (w i v : ℤ)

omit [Fintype G] [Group G] [Fintype I] in
lemma choose_fixed (hw : ∀ i g v, w i (ρ i g v) = w i v)
    (a : Vec I) : Fixed ρ (chooseAt w a) := by
  intro i g v hv
  exact mem_filter.mpr ⟨mem_univ _,by rw [hw]; exact (mem_filter.mp hv).2⟩

lemma choose_hits (hw : ∀ e, H e → N ≤ ∑ i, w i (e i)) {a : Vec I}
    (hm : ∑ i, a i < (N:ℤ)) : Hits H (chooseAt w a) := by
  intro e he
  by_contra! h
  have hc : ∑ i, (w i (e i):ℤ) ≤ ∑ i, a i := by
    apply sum_le_sum
    exact fun i _ => le_of_not_gt fun ht => h i (mem_filter.mpr ⟨mem_univ _,ht⟩)
  exact hm.not_ge ((show (N:ℤ) ≤ ∑ i, (w i (e i):ℤ) by exact_mod_cast hw _ he).trans hc)

lemma choose_price (w : I → V → ℕ) (a : Vec I) :
    (cost (chooseAt w a):ℤ) = price w a := by
  simp only [cost,chooseAt,card_filter,price,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

omit [Fintype G] [Group G] in
theorem threshold {D : I → Finset V} (hp : 0 < N)
    (hw : ∀ i g v, w i (ρ i g v) = w i v)
    (he : ∀ e, H e → N ≤ ∑ i, w i (e i))
    (hd : ∀ X, Hits H X → Fixed ρ X → cost D ≤ cost X) :
    Bound w (N-1) (cost D) := by
  intro a _ ha
  rw [← choose_price]
  exact_mod_cast hd _ (choose_hits he (a := a) (by omega)) (choose_fixed hw a)

theorem upper {d : ℕ} (hd : 2 ≤ d) {σ : Fin d → G → Equiv.Perm V}
    {Γ : (Fin d → V) → Prop} {X Y : Fin d → Finset V}
    (hr : Action σ) (hs : Stable σ Γ) (hx : Hits Γ X)
    (hy : ∀ Z, Hits Γ Z → Fixed σ Z → cost Y ≤ cost Z) :
    let m := Fintype.card G - 1
    let L := level d m
    (d:ℤ)*L*(L+1:ℤ)*cost Y ≤ 2*((d:ℤ)*L-m)*(Fintype.card G * (cost X:ℤ)) := by
  have h := averaged hd (threshold Fintype.card_pos (tally_fixed hr X) (tally_hits hs hx) hy)
  have hh : (∑ i, ∑ v, (tally σ X i v : ℤ)) = Fintype.card G * (cost X:ℤ) := by
    exact_mod_cast tally_cost σ X
  rw [hh] at h
  exact h

end CyclicCovers
