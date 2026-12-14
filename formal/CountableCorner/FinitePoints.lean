import CountableCorner.FiniteRange

/-! A finite approximation misses the infinitely many disjoint tests
needed to lift an element divisible by independent square-zero scalars. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}
open Dust Filter

lemma Approx.noDust (h : Approx R) (e a : ℕ → R) (ea : ∀ n, e n * a n = a n)
    (t : ∀ i k : ℕ, i ≠ k → e i * a k = 0) (sq : ∀ n, a n * a n = 0)
    (ne : ∀ n, a n ≠ 0) : False := by
  let r := Dust.rows e a
  have c : CP R (Label r) := cp_quotient (free_size ℕ) (rel r) (size_range _ _)
  obtain ⟨f,k,w⟩ := h _ c (v r 0)
  let D := fun n => LinearMap.ker (a n • probe e a t n)
  have u (y) : ∀ᶠ n in atTop, y ∈ D n := by
    obtain ⟨s,_,z⟩ := Dust.finite e a t y
    exact z.mono fun n v => by
      rw [show D n = _ from rfl,LinearMap.mem_ker,LinearMap.smul_apply,smul_eq_mul,v,
        mul_left_comm,sq,mul_zero]
  obtain ⟨n,d⟩ := (k.bound _ u).exists
  have l := d (v r (n+1))
  change a n • probe e a t n (f (v r (n+1))) = 0 at l
  have p := bind e a n
  rw [map_smul,map_smul] at p
  change e n • v r 0 = a n • v r (n+1) at p
  have b := congrArg f p
  rw [map_smul,map_smul,w] at b
  apply ne n
  calc
    _ = probe e a t n (e n • v r 0) := by
      rw [map_smul,probe,fromLabels_val,smul_eq_mul]
      simp [detector,ea]
    _ = 0 := by rw [b,map_smul,l]

lemma Approx.finite (h : Approx R) (d : RegularPowers R) : (Bad R).Finite := by
  by_contra n
  obtain ⟨e,w,u⟩ := disjoint _ d n
  choose m hm j v using (fun i => show ∃ m : Ideal R, m.IsMaximal ∧ ¬FieldAt m ∧ e i ∉ m from u i)
  choose a ea sq ne using fun i => nilspot d (hm i).isPrime (j i) ⟨v i,w.square i⟩
  apply h.noDust e a ea _ sq ne
  intro i k l
  rw [←ea k,←mul_assoc,w.disj _ _ l,zero_mul]

end
end CountableCorner
