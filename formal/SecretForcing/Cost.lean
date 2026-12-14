import SecretForcing.Amplifier

/-! # Privacy and costs of the explicit 53-participant scheme -/
namespace SecretForcing.Amp
open Thirty Thirty.Label Thirty.Form Site RankGap
noncomputable section

def original53 : Rank Site := Coset.rank K (by norm_num : (1:ℝ) < 2)

structure Access53 (r : Rank Site) : Prop where
  hide : ∀ {S}, Free53 S → r.c D S = 1
  read : ∀ {S}, ¬Free53 S → r.c D S = 0

structure Fit53 (r : Rank Site) (ε : ℝ) : Prop extends Access53 r where
  nn : 0 ≤ ε
  cap : ∀ l, r.h {l} ≤ 2 + ε

private lemma range_le (l : Site) (P : Letter → Prop) (n : ℕ)
    (hs : Nat.card {z : Letter // P z} = n) (h : ∀ x d p, P (raw l x d p)) :
    (K l).index ≤ n := by
  have he (x : (msg l).range) : P x.val := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy]
    exact h _ _ _
  rw [K,AddSubgroup.index_toSubgroup,AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange _).toEquiv,← hs]
  exact Nat.card_le_card_of_injective
    (fun x : (msg l).range => (⟨x.val,he x⟩ : {z : Letter // P z}))
    (fun _ _ hxy => Subtype.ext (congrArg (fun a : {z : Letter // P z} => a.val) hxy))

lemma d_index : (K (old dealer)).index = 2 := by
  have h := range_le (old dealer) (fun z => 2*z.1 = 0 ∧ z.2 = 0) 2
    (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (fun x d p => by simp [raw,share,value,bias,filler,show (2:R)*2 = 0 by decide])
  have h1 : (K (old dealer)).index ≠ 1 := by
    intro hi
    apply (hidden ∅).mp ⟨0,0,by simp⟩
    rw [Subgroup.index_eq_one.mp hi]
    exact le_top
  have hp := Coset.ipos (K (old dealer))
  omega

lemma max_index (l : Site) : (K l).index ≤ 4 := by
  suffices (∀ x d p, (raw l x d p).2 = 0) ∨
      (∀ x d p, 2*(raw l x d p).1 = 0 ∧ 2*(raw l x d p).2 = 0) by
    rcases this with h|h
    · exact range_le _ (fun z => z.2 = 0) 4
        (by rw [Nat.card_eq_fintype_card]; decide +kernel) h
    · exact range_le _ (fun z => 2*z.1 = 0 ∧ 2*z.2 = 0) 4
        (by rw [Nat.card_eq_fintype_card]; decide +kernel) h
  rcases l with (_|(_|_)|(_|_))|_|_|_|_
  all_goals solve
    | left; simp [raw,filler]
    | right; simp [raw,share,value,bias,τtwo,mul_add,low_zero,
        show (2:R)*2 = 0 by decide]

theorem access53 : Access53 original53 := by
  have h (S) := Coset.conditional K S Nat.prime_two (old dealer) inferInstance d_index
  simp only [Nat.cast_ofNat] at h
  constructor
  · intro S hs
    exact (h S).trans (if_neg ((hidden S).mp hs))
  · intro S hs
    rw [hidden,not_not] at hs
    exact (h S).trans (if_pos hs)

theorem original_fits : Fit53 original53 0 := by
  refine ⟨access53,le_rfl,fun l => ?_⟩
  change Real.logb 2 (Coset.ker K {l}).index ≤ _
  rw [Coset.single]
  have h0 : (1 : ℝ) < 2 := by norm_num
  have h := Real.logb_le_logb_of_le h0
    (show 0 < ((K l).index : ℝ) by exact_mod_cast Coset.ipos _)
    (show ((K l).index : ℝ) ≤ 2^2 by norm_num; exact_mod_cast max_index l)
  simpa [Real.logb_pow,Real.logb_self_eq_one h0] using h

end
end SecretForcing.Amp
