import SteinerMatching.Tight
import SteinerMatching.Center

/-! The lower half of the metric sandwich from a tight neighbor. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

variable {D : Matrix ι} {p : Point ι} (a : Opt D p)
include a

lemma Opt.nonnegative (tr : ∀ i j l, D i l ≤ D i j+D j l) (hk : 2 < Fintype.card ι) (j : ι) :
    0 ≤ p.1 j := by
  by_contra! hn
  let v : Point ι := (fun i => (if i=j then (2:ℝ) else 0)-1,0)
  have hv : Legal p v := ⟨fun _ _ => le_rfl,fun _ _ => rfl⟩
  apply a.reject hv
  · intro i l hil he
    by_cases hi : i=j
    · subst i;simp [edge_val,v,price,Ne.symm hil];norm_num
    by_cases hl : j=l
    · subst l;simp [edge_val,v,price,hil];norm_num
    have h₁ := a.upper i j hi
    have h₂ := a.upper j l hl
    rw [edge_val] at h₁ h₂ he
    linarith only [h₁,h₂,he,tr i j l,hn,price_triangle a.pos i j l]
  left
  have hk' : 2 < k := by exact_mod_cast hk
  simp [v,expense_val,sum_sub_distrib,hk']

lemma Opt.geodesic (sym : ∀ i j, D i j = D j i) (i j : ι) :
    ∃ l, i≠l ∧ D i l=edge i l p ∧ price p.2 j l=price p.2 i j+price p.2 i l := by
  obtain ⟨l,hne,he,ht⟩ := a.deep sym i j
  refine ⟨l,hne,he,?_⟩
  rw [price,price,price,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases (a.pos s).eq_or_lt with hs|hs
  · simp [← hs]
  have h := ht s hs
  simp only [near_iff] at h
  by_cases hi : i∈s <;> by_cases hj : j∈s <;> by_cases hl : l∈s <;>
    simp [sep,hi,hj,hl] at *

lemma Opt.left_lower (sym : ∀ i j, D i j=D j i) (tr : ∀ i j l, D i l ≤ D i j+D j l)
    (refl : ∀ i, D i i=0) (hk : 2 < Fintype.card ι) (i j : ι) :
    p.1 i-p.1 j+price p.2 i j ≤ D i j := by
  obtain ⟨l,_,he,hh⟩ := a.geodesic sym i j
  have hu : D j l ≤ edge j l p := by
    by_cases h : j=l
    · subst l;rw [refl,edge_val,price_refl];linarith [a.nonnegative tr hk j]
    exact a.upper j l h
  rw [edge_val] at he hu
  linarith only [he,hh,hu,tr i j l]

lemma Opt.lower (sym : ∀ i j, D i j=D j i) (tr : ∀ i j l, D i l ≤ D i j+D j l)
    (refl : ∀ i, D i i=0) (hk : 2 < Fintype.card ι) (i j : ι) :
    |p.1 i-p.1 j|+price p.2 i j ≤ D i j := by
  rw [← le_sub_iff_add_le,abs_le]
  have h := a.left_lower sym tr refl hk j i
  rw [sym j i,price_symm] at h
  constructor <;> linarith [a.left_lower sym tr refl hk i j]

end SteinerMatching.Dual
