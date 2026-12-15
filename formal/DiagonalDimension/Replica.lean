import DiagonalDimension.PairCondition

/-! Parallel readings of independent samples, before and after cell conditioning. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable (J : Type*) [Fintype J] [DecidableEq J] (μ : Law Ω) (f : Ω → X)
def replica (x : J → Ω) (j : J) := f (x j)

lemma maps_at (j : J) : maps (iid J μ) μ (fun x => x j) := fun g => iid_one μ g j

lemma replica_prob (x : J → Ω) :
    prob (iid J μ) (replica J f) (replica J f x) = ∏ i, prob μ f (f (x i)) := by
  unfold prob mass
  simp only [sum_filter,iid,joint,replica,funext_iff]
  rw [Fintype.prod_sum (fun i y => if f y = f (x i) then μ.p y else 0)]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_ite_zero]
  simp only [mem_univ,forall_true_left]

lemma replica_entropy :
    (iid J μ).H (replica J f) = (Fintype.card J:ℝ) * μ.H f := by
  rw [H_mean,H_mean]
  have hh : ∀ x, 0 < (iid J μ).p x →
      -Real.log (prob (iid J μ) (replica J f) (replica J f x)) =
      ∑ j, -Real.log (prob μ f (f (x j))) := by
    intro x hx
    rw [replica_prob,Real.log_prod (fun j _ => (prob_pos μ f ((maps_at J μ j).positive hx)).ne'),
      sum_neg_distrib]
  rw [mean_eq _ hh,mean_sum]
  simp only [maps_at J μ _ (fun y => -Real.log (prob μ f (f y))),
    sum_const,nsmul_eq_mul,card_univ]

lemma replica_post {x : J → Ω} (hx : 0 < (iid J μ).p x) :
    post (iid J μ) (replica J f) x = joint (fun j => post μ f (x j)) := by
  suffices he : (post (iid J μ) (replica J f) x).p =
      (joint fun j => post μ f (x j)).p by
    exact (show ∀ a b : Law (J → Ω), a.p = b.p → a = b by
      rintro ⟨a,_,_⟩ ⟨b,_,_⟩ (h : a = b)
      subst b
      rfl) _ _ he
  funext z
  have h := replica_prob J μ f x
  simp only [prob_cell] at h
  rw [post_p _ _ hx,h]
  simp only [joint,post_p μ f ((maps_at J μ _).positive hx),prod_ite_zero,prod_div_distrib,
    mem_univ,forall_true_left,replica,funext_iff]
  rfl

lemma CE_post (k : Ω → K) (g : Ω → Y) :
    CE μ (finer k f) g = mean μ (fun x => CE (post μ k x) f g) := by
  rw [←sub_eq_of_eq_add' (CE_chain μ k f g),CE_eq,CE_eq,←mean_sub]
  rfl

lemma CE_replica (g : (J → Ω) → Y) (k : (J → Ω) → K) :
    CE (iid J μ) (finer (replica J f) k) g =
      mean (iid J μ) (fun x => CE (joint (fun j => post μ f (x j))) k g) := by
  rw [CE_post]
  exact mean_eq _ fun x hx => by rw [replica_post J μ f hx]

end DiagonalDimension
