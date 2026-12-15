import PricedCover.Team

/-! Diagonal labels, with arbitrary nonnegative integral vertex prices. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

def channel (p m : ℕ) (a : V → ℕ) :
    (V → Cyc p m) →ₗ[ℤ] (V → Cyc p m) where
  toFun x v := p^(m-a v) • x v
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c x := by
    funext v
    change p^(m-a v) • (c • x v) = c • p^(m-a v) • x v
    exact smul_comm _ _ _

def coord (p m : ℕ) (a : V → ℕ) : Obs p m V :=
  (channel p m a).ker

lemma coord_iff (a : V → ℕ) (x : V → Cyc p m) :
    x ∈ coord p m a ↔ ∀ v, p^(m-a v) • x v = 0 := by
  rw [coord,LinearMap.mem_ker]
  exact ⟨fun h v => congrFun h v,fun h => funext h⟩

lemma coord_scale [NeZero p] (hp : p.Prime) {a : V → ℕ} {x : V → Cyc p m}
    (h : x ∈ coord p m a) (v : V) : ∃ y, x v = p^(a v) • y := by
  have e := (coord_iff a x).mp h v
  by_cases t : a v ≤ m
  · obtain ⟨z,hz⟩ := up_range hp (Nat.sub_le m (a v)) (x v) e
    refine ⟨((z.val:ℤ):Cyc p m),?_⟩
    unfold up at hz
    rwa [Nat.sub_sub_self t,eq_comm] at hz
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge t),pow_zero,one_smul] at e
  exact ⟨0,by rw [e,smul_zero]⟩

lemma coord_cost [NeZero p] [Fintype V] (hp : p.Prime) (a : V → ℕ) :
    size (coord p m a) ≤ p^(∑ v, a v) := by
  classical
  let b := fun v => min (a v) m
  let q := channel p m a
  have images (y : q.range) (v : V) : ∃ z : Cyc p (b v), up m z = y.val v := by
    apply up_range hp (min_le_right _ _)
    obtain ⟨y,⟨x,rfl⟩⟩ := y
    change p^(b v) • (p^(m-a v) • x v) = 0
    rw [←mul_smul,←pow_add,show b v + (m - a v) = m by unfold b; omega]
    exact kill _
  choose f hf using images
  have inj : Injective f := by
    intro y z h
    apply Subtype.ext
    exact funext fun v => (hf y v).symm.trans (by rw [h,hf])
  change Nat.card ((V → Cyc p m) ⧸ q.ker) ≤ _
  rw [Nat.card_congr (LinearMap.quotKerEquivRange q).toEquiv]
  apply le_trans (Nat.card_le_card_of_injective f inj)
  rw [digits_size]
  exact Nat.pow_le_pow_right hp.pos (sum_le_sum (fun _ _ => min_le_left _ _))

lemma top_size [Fintype V] [NeZero p] : size (⊤ : Obs p m V) = 1 := by
  unfold size
  exact Nat.card_unique

lemma edge_kill [Fintype I] [DecidableEq I] [NeZero p] (hp : p.Prime)
    (c : (I → V) → ℕ) (d : I → V) (s : Finset I)
    (a : I → V → ℕ) (b : (I → V) → ℕ)
    (ok : c d ≤ (∑ i ∈ s, a i (d i)) + b d) :
    Vanishes (fun i => coord p m (a i)) (coord p m b) s (edge c d) := by
  intro x hx z hz
  have pair (i : I) : ∃ y : Cyc p m, x i (d i) =
      p^(if i ∈ s then a i (d i) else 0) • y := by
    by_cases h : i ∈ s
    · rw [if_pos h]; exact coord_scale hp (hx i h) _
    exact ⟨x i (d i),by simp [h]⟩
  choose y hy using pair
  obtain ⟨w,hw⟩ := coord_scale hp hz d
  have hsum : (∑ i, if i ∈ s then a i (d i) else 0) = ∑ i ∈ s, a i (d i) := by
    rw [←sum_filter]
    simp
  unfold edge
  simp only [hy,hw,nsmul_eq_mul,prod_mul_distrib,←Nat.cast_prod,prod_pow_eq_pow_sum,hsum]
  have zz : p^((∑ i ∈ s, a i (d i))+(m-c d)+b d) • (1:Cyc p m) = 0 :=
    scale_zero (by omega : m ≤ (∑ i ∈ s, a i (d i))+(m-c d)+b d) (kill 1)
  rw [nsmul_eq_mul,mul_one,pow_add,pow_add,Nat.cast_mul,Nat.cast_mul] at zz
  rw [mul_mul_mul_comm,←mul_assoc _ _ (w : Cyc p m)]
  grind

end
end PricedCover
