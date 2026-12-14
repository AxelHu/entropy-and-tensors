import CountableCorner.FiniteRange

/-! A finite approximant cannot follow an infinite chain of proper
cyclic inclusions. This applies before any localization. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}
namespace Bass
variable (a : ℕ → R)

def rows (i : ℕ) := gen R i - a i • gen R (i+1)
abbrev u := v (rows a)
def t : ℕ → R
| 0 => 1
| i+1 => t i * a i

lemma next (i : ℕ) : u a i = a i • u a (i+1) := by
  have h := q_rel (rows a) i
  rw [rows,map_sub,map_smul,sub_eq_zero] at h
  exact h

lemma times (n : ℕ) : u a 0 = t a n • u a n := by
  induction n with
  | zero => simp [t]
  | succ n ih => rw [ih,next _ n,t,mul_smul]

lemma prior (i n : ℕ) (k : i ≤ n) : u a i ∈ R ∙ u a n := by
  induction n, k using Nat.le_induction with
  | base => exact mem_span_singleton_self _
  | succ n _ ih =>
    obtain ⟨r,hr⟩ := mem_span_singleton.mp ih
    exact mem_span_singleton.mpr ⟨r*a n,by rw [mul_smul,←next,hr]⟩

lemma inside {n : ℕ} {y : Label (rows a)} (k : y ∈ head (rows a) n) : y ∈ R ∙ u a n := by
  obtain ⟨c,rfl,g⟩ := k
  have l : c = ∑ i ∈ c.support, c i • gen R i := by
    simpa only [gen,Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.sum] using
      (Finsupp.sum_single c).symm
  rw [l]
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (prior a i n (by
    by_contra h;exact (Finsupp.mem_support_iff.mp hi) (g _ (not_le.mp h).le)))

lemma action (h : Approx R) : ∃ (n : ℕ) (r : R), u a 0 = (a n*r) • u a 0 := by
  obtain ⟨f,n,w,k⟩ := h.row (rows a)
  obtain ⟨r,p⟩ := mem_span_singleton.mp (inside a (k (u a (n+1))))
  refine ⟨n,r,?_⟩
  calc
    _ = f (t a (n+1) • u a (n+1)) := by rw [←times];exact w.symm
    _ = (a n*r) • u a 0 := by
      rw [map_smul,←p,t,times a n,←mul_smul,←mul_smul]
      ring_nf

end Bass
end
end CountableCorner
