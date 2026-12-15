import PricedCover.Countdown

/-! Balanced quotas attain the sharp constant after truncation. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] {r n : ℕ}

lemma top_mass (f : I → ℕ) (hr : r ≤ Fintype.card I) :
    ∃ s : Finset I, s.card = r ∧ r * (∑ i, f i) ≤ Fintype.card I * ∑ i ∈ s, f i := by
  have select : ∃ s : Finset I, s.card = r ∧ ∀ i ∈ s, ∀ j ∈ sᶜ, f j ≤ f i := by
    induction r with
    | zero => exact ⟨∅,by simp⟩
    | succ r ih =>
      obtain ⟨s,es,good⟩ := ih (Nat.le_of_succ_le hr)
      have z : sᶜ.Nonempty := card_pos.mp (by rw [card_compl,es];omega)
      obtain ⟨a,ha,mx⟩ := exists_max_image _ f z
      refine ⟨insert a s,by rw [card_insert_of_notMem (mem_compl.mp ha),es],?_⟩
      intro i hi j hj
      have hj' : j ∈ sᶜ := mem_compl.mpr fun h => mem_compl.mp hj (mem_insert_of_mem h)
      rcases mem_insert.mp hi with rfl|h
      · exact mx _ hj'
      exact good i h _ hj'
  obtain ⟨s,es,g⟩ := select
  refine ⟨s,es,?_⟩
  have le : ∑ _i ∈ s, ∑ j ∈ sᶜ, f j ≤ ∑ i ∈ s, ∑ _j ∈ sᶜ, f i :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => g i hi j hj
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum] at le
  have q : Fintype.card I = s.card + sᶜ.card := by rw [card_compl,es];omega
  rw [←sum_add_sum_compl s f,mul_add,q,add_mul,←es]
  exact Nat.add_le_add_left le _

def quota (n : ℕ) (s : Finset I) (i : I) := n + if i ∈ s then 1 else 0

lemma quota_sum (s : Finset I) :
    ∑ i, quota n s i = Fintype.card I * n + s.card := by
  simp [quota,sum_add_distrib]

variable [Fintype V]
lemma quota_balance (s : Finset I) (h : I → V → ℕ) :
    ((n : ℚ)+1)*(n+2)*pot h (quota n s) + ↑(∑ i ∈ s, ∑ v, h i v) =
       ((n : ℚ)+2) * cost h := by
  rw [pot,cost,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum]
  have q : ∑ i ∈ s, (↑(∑ v, h i v) : ℚ) =
      ∑ i, if i ∈ s then (↑(∑ v, h i v) : ℚ) else 0 := by
    rw [←sum_filter];simp
  rw [q,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [pay,quota,if_pos hi,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  simp only [pay,quota,if_neg hi,add_zero]
  field_simp

variable [Nonempty I]
theorem balanced_conversion (h : I → V → ℕ)
    (hm : m = Fintype.card I * n + r + 1) (hr : r ≤ Fintype.card I) :
    ∃ a, PowerCover (fun e => min m (Prices h e)) a ∧
      (∀ i v, h i v = 0 → a i v = 0) ∧
      Fintype.card I * ((n+1)*(n+2)) * cost a + m * r * cost h ≤
        m * Fintype.card I * (n+2) * cost h := by
  obtain ⟨s,es,high⟩ := top_mass (fun i => ∑ v, h i v) hr
  have z := quota_sum (n:=n) s
  rw [es] at z
  obtain ⟨a,ha,off,le⟩ := timed_cover h (quota n s) z
  refine ⟨a,by rwa [hm],off,?_⟩
  have e := quota_balance (n:=n) s h
  have me : (m : ℚ) = ↑(Fintype.card I * n + r) + (1 : ℚ) := by rw [hm,Nat.cast_add,Nat.cast_one]
  rw [←me] at le
  have u : (r : ℚ) * cost h ≤ (Fintype.card I : ℚ) * ↑(∑ i ∈ s, ∑ v, h i v) := by
    exact_mod_cast high
  apply Nat.cast_le (α:=ℚ) |>.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  have le₁ := mul_le_mul_of_nonneg_left le
      (show (0 : ℚ) ≤ Fintype.card I * (((n : ℚ)+1)*(n+2)) by positivity)
  have le₂ := mul_le_mul_of_nonneg_left u (show (0 : ℚ) ≤ m by positivity)
  have e' := congrArg (fun x : ℚ => (m : ℚ) * Fintype.card I * x) e
  dsimp only at e'
  linarith

end
end PricedCover
