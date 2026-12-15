import PricedCover.Endpoints

/-! One deterministic round of the integer conversion algorithm.
The extension property holds for matroid bases and independent sets. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I]

def Extends (F : Family I) : Prop :=
  ∀ X : Finset I, ∀ s ∈ F, ∀ t ∈ F, ∃ u ∈ F,
    s ∩ X ⊆ u ∩ X ∧ (t ∩ X).card ≤ (u ∩ X).card

def mark (n : ℕ) := if n = 0 then 0 else 1

lemma mark_le (n : ℕ) : mark n ≤ n := by
  unfold mark;split <;> omega

lemma pay_disjoint (s : Finset I) (a : I → ℕ) :
    (∑ i ∈ s, mark (a i)) = (s ∩ univ.filter (fun i => a i ≠ 0)).card := by
  have e : (s ∩ univ.filter (fun i => a i ≠ 0)) = s.filter (fun i => a i ≠ 0) := by
    ext i; simp
  rw [e,←Nat.cast_id (s.filter _).card,←sum_boole]
  simp [mark]

lemma team_bump (F : Family I) (valid : Valid F) (hF : Extends F)
    (a b : I → ℕ) (off : ∀ i, a i = 0 → b i = 0) (s : Finset I) (hs : s ∈ F) :
    gain F b + (∑ i ∈ s, mark (a i)) ≤ gain F (fun i => b i + mark (a i)) := by
  let X := univ.filter fun i => a i ≠ 0
  obtain ⟨r,hr,e⟩ := gain_achieved valid b
  obtain ⟨u,hu,sub,le⟩ := hF X r hr s hs
  have eq (t : Finset I) : (∑ i ∈ t, b i) = ∑ i ∈ t ∩ X, b i := by
    symm
    apply sum_subset inter_subset_left
    intro i hi n
    apply off
    by_contra nz
    exact n (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,nz⟩⟩)
  apply le_trans _ (le_sup (f:=fun z => ∑ i ∈ z, (b i + mark (a i))) hu)
  change _ ≤ ∑ i ∈ u, (b i + mark (a i))
  rw [sum_add_distrib,e,eq r,eq u,pay_disjoint,pay_disjoint]
  exact Nat.add_le_add (sum_le_sum_of_subset_of_nonneg sub (by intros;omega)) le

def residual (a : I → V → ℕ) (s : Finset I) (i : I) (v : V) :=
  if i ∈ s then a i v - mark (a i v) else a i v

def liftRound (a b : I → V → ℕ) (i : I) (v : V) := b i v + mark (a i v)

lemma lower_round (a : I → V → ℕ) (s : Finset I) (e : I → V) :
    (∑ i, a i (e i)) = (∑ i, residual a s i (e i)) + (∑ i ∈ s, mark (a i (e i))) := by
  have e₀ : (∑ i ∈ s, mark (a i (e i))) = ∑ i, if i ∈ s then mark (a i (e i)) else 0 := by
    rw [←sum_filter];simp
  rw [e₀,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold residual
  split
  · exact (Nat.sub_add_cancel (mark_le _)).symm
  · simp

def Prices (a : I → V → ℕ) (e : I → V) := ∑ i, a i (e i)

lemma lift_round (F : Family I) (valid : Valid F) (hF : Extends F)
    (a b : I → V → ℕ) (s : Finset I) (hs : s ∈ F)
    (off : ∀ i v, residual a s i v = 0 → b i v = 0)
    (h : Covers F (Prices (residual a s)) b) :
    Covers F (Prices a) (liftRound a b) := by
  intro e
  unfold Prices
  rw [lower_round a s e]
  apply le_trans (Nat.add_le_add_right (h e) _)
  apply team_bump F valid hF (fun i => a i (e i)) (fun i => b i (e i)) _ s hs
  intro i iz
  exact off _ _ (by simp [residual,iz])

end
end PricedCover
