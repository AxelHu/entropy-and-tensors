import ExtremeBalls.Packing

/-! A finite Bernoulli average. The event that a given set is included has the expected weight. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

variable {V α : Type} {X Y T : Finset V} {p : ℝ} {f g : Finset V → ℝ}

def wt (p : ℝ) (n j : ℕ) := p^j * (1-p)^(n-j)

def avg (p : ℝ) (X : Finset V) (f : Finset V → ℝ) :=
  ∑ R ∈ X.powerset, wt p #X #R * f R

lemma avg_le (hp : p ∈ Set.Icc (0:ℝ) 1) (h : ∀ R, f R ≤ g R) :
    avg p X f ≤ avg p X g := by
  have h₀ := hp.1
  have h₁ := sub_nonneg.mpr hp.2
  exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (h R) (by unfold wt; positivity)

lemma avg_sum (I : Finset α) (f : α → Finset V → ℝ) :
    avg p X (fun R => ∑ i ∈ I, f i R) = ∑ i ∈ I, avg p X (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma avg_add (p : ℝ) (X : Finset V) (f g : Finset V → ℝ) :
    avg p X (fun R => f R + g R) = avg p X f + avg p X g := by
  simp only [avg,mul_add,sum_add_distrib]

lemma avg_sub (p : ℝ) (X : Finset V) (f g : Finset V → ℝ) :
    avg p X (fun R => f R - g R) = avg p X f - avg p X g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_scale (p : ℝ) (X : Finset V) (c : ℝ) (f : Finset V → ℝ) :
    avg p X (fun R => c * f R) = c * avg p X f := by
  simp only [avg,mul_sum,mul_left_comm c]

lemma avg_const (p : ℝ) (X : Finset V) (c : ℝ) : avg p X (fun _ => c) = c := by
  rw [avg,← sum_mul,sum_powerset]
  simp_rw [sum_powersetCard (f:=fun j => wt p #X j),nsmul_eq_mul,mul_comm (↑(_ : ℕ):ℝ)]
  rw [show (∑ j ∈ range (#X+1), wt p #X j * ↑((#X).choose j)) = (p+(1-p))^#X from
    (add_pow _ _ _).symm,add_sub_cancel,one_pow,one_mul]

variable [DecidableEq V]

lemma avg_insert {x : V} (hx : x ∉ X) (h : ∀ R ⊆ X, f (insert x R) = f R) :
    avg p (insert x X) f = avg p X f := by
  rw [avg,sum_powerset_insert hx,← sum_add_distrib,avg,card_insert_of_notMem hx]
  refine sum_congr rfl fun R hr => ?_
  have hs := mem_powerset.mp hr
  have hl := card_le_card hs
  rw [h R hs,card_insert_of_notMem (fun e => hx (hs e))]
  unfold wt
  rw [show #X+1-#R = #X-#R+1 by omega,show #X+1-(#R+1) = #X-#R by omega,pow_succ,pow_succ]
  ring

lemma avg_restrict (hy : Y ⊆ X)
    (h : ∀ R R' : Finset V, R ∩ Y = R' ∩ Y → f R = f R') :
    avg p X f = avg p Y f := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases he : X ⊆ Y
    · rw [Subset.antisymm he hy]
    obtain ⟨x,hx,hx'⟩ := not_subset.mp he
    have hs : Y ⊆ X.erase x := fun _ hm =>
      mem_erase.mpr ⟨fun e => hx' (e ▸ hm),hy hm⟩
    have ht : avg p (insert x (X.erase x)) f = avg p (X.erase x) f := by
      refine avg_insert (notMem_erase _ _) fun R _ => h _ _ ?_
      ext y
      by_cases e : y=x <;> simp [e,hx']
    rw [insert_erase hx] at ht
    exact ht.trans (ih _ (erase_ssubset hx) hs)

lemma avg_contain (ht : T ⊆ X) :
    avg p X (fun R => if T ⊆ R then 1 else 0) = p^#T := by
  rw [avg_restrict ht (fun R R' e => by
    simp only [← inter_eq_right]; rw [e]),avg,
    sum_eq_single_of_mem T (mem_powerset.mpr Subset.rfl)]
  · simp [wt]
  intro R hr he
  rw [if_neg (fun h => he (Subset.antisymm (mem_powerset.mp hr) h)),mul_zero]

end ExactTuza
