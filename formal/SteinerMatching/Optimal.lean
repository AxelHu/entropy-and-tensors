import SteinerMatching.Dual

/-! Existence by finite linear optimization and the uniform fractional matching. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

lemma odd_compl (he : Even (Fintype.card ι)) {s : Finset ι} (hs : Odd s.card) :
    Odd sᶜ.card := by
  rw [card_compl]
  have h := card_le_univ s
  rw [Nat.odd_iff] at hs ⊢
  rw [Nat.even_iff] at he
  omega

variable {D : Matrix ι} {p : Point ι}
lemma Valid.priced (h : Valid D p) {s : Finset ι} (hs : 0 < p.2 s) : Odd s.card :=
  by_contra fun hu => hs.ne' (h.odd _ hu)

lemma Valid.lower (h : Valid D p) (he : Even (Fintype.card ι)) (hk : 1 < k) :
    total (off D)/(k-1) ≤ expense p := by
  have hf : (k-1)*(∑ s, p.2 s) ≤ total (price p.2) := by
    have ht := total_price p.2 (f:=fun _ _ => 1) (fun _ _ => rfl)
    simp only [mul_one] at ht
    rw [ht]
    refine sum_priced h.pos fun s hp => ?_
    rw [cross_const,mul_one]
    have hs := h.priced hp
    have hc := odd_compl he hs
    rw [Nat.odd_iff] at hs hc
    have ha : 1 ≤ (s.card:ℝ) := by exact_mod_cast show 1 ≤ s.card by omega
    have hb : 1 ≤ (sᶜ.card:ℝ) := by exact_mod_cast show 1 ≤ sᶜ.card by omega
    nlinarith [side_sum s]
  have hh : total (fun i j => off D i j + price p.2 i j) ≤
      total (off fun i j => p.1 i + p.1 j) := by
    apply total_mono
    intro i j
    by_cases e : i=j
    · subst j; simp [off]
    have hu := h.upper _ _ e
    rw [edge_val] at hu
    simpa only [off,if_neg e] using le_sub_iff_add_le.mp hu
  rw [total_add] at hh
  have hr : total (off fun i j => p.1 i + p.1 j) = (k-1)*∑ i, p.1 i := by
    rw [total_off]
    simp only [total,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,card_univ]
    ring
  rw [div_le_iff₀ (by linarith),expense_val]
  linarith only [hh,hr,hf]

lemma any_valid [Nonempty ι] (D : Matrix ι) : ∃ p, Valid D p := by
  obtain ⟨⟨a,b⟩,_,hb⟩ := exists_max_image univ (fun ij : ι × ι => D ij.1 ij.2) univ_nonempty
  refine ⟨(fun _ => D a b/2,fun _ => 0),fun i j _ => ?_,fun _ => le_rfl,fun _ _ => rfl⟩
  simp only [edge_val,price,zero_mul,sum_const_zero]
  have h : D i j ≤ D a b := hb (i,j) (mem_univ _)
  linarith

theorem optimal (D : Matrix ι) (he : Even (Fintype.card ι)) (hk : 2 ≤ Fintype.card ι) :
    ∃ p, Opt D p := by
  have hcard : 1 < k := by exact_mod_cast hk
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p,h⟩ := any_valid D
  have h₁ : ∀ x, (constraints D).Feasible x → total (off D)/(k-1) ≤ expense x :=
    fun x hx => (feasible.mp hx).lower he hcard
  have h₂ : ∀ x, (constraints D).Feasible x → 0 ≤ penalty size x := by
    intro x hx
    rw [penalty_val]
    exact sum_nonneg fun s _ => mul_nonneg ((feasible.mp hx).pos _) (Nat.cast_nonneg _)
  have h₃ : ∀ x, (constraints D).Feasible x → 0 ≤ penalty load x := by
    intro x hx
    rw [penalty_val]
    refine sum_nonneg fun s _ => mul_nonneg ((feasible.mp hx).pos _) ?_
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by unfold size;exact_mod_cast card_le_univ s))
  obtain ⟨x,hx⟩ := (constraints D).best _ _ _ h₁ h₂ h₃ (feasible.mpr h)
  exact ⟨x,feasible.mp hx.ok,fun v hv => hx.test hv.preserve⟩
end SteinerMatching.Dual
