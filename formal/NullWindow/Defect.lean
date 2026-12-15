import NullWindow.Complete

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable [FiniteDimensional K V] {s : Finset (Submodule K V)} {A : Submodule K V}

lemma deficit (hs : uniform s r) (hw : width s = n) (hn : finrank K V = n) (ha : n = r+a)
    (hA : finrank K A ≤ d) (hS : strip A (h+2) ≤ bands s (h+2)) :
    n.choose (h+2) ≤ volume s (h+2) + d*(a+d)*n.choose h := by
  have h1 := from_inside hs n hn hA (h+1)
  have hc := cod_add A
  have he : width (insert A s) = n := by
    have h2 : width s ≤ width (insert A s) :=
      cod_antitone (le_iInf fun i => le_iInf fun hi =>
        common_le (mem_insert_of_mem hi))
    rw [hw,width] at h2
    rw [width]
    have := cod_add (common (insert A s))
    omega
  rw [he,rank_insert hS] at h1
  have hu := choose_upper (show cod A ≤ n by omega) (h+1)
  have hl := choose_upper (show r-d ≤ n by omega) h
  have hv : (n-cod A)*n.choose (h+1) ≤ (n-cod A)*(r-d).choose (h+1)+d*(a+d)*n.choose h := by
    have e := Nat.mul_le_mul_left (n-cod A) hl
    rw [mul_add,←mul_assoc] at e
    exact e.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by omega) (by omega))) _)
  simp only [show h+1+1=h+2 by omega] at hu h1
  omega

variable {ι : Type} [DecidableEq ι] {u : Finset ι}

/-- The price of the exterior deficiency inside a cluster which spans
the entire (r+a)-space. Here D can be taken to be k(k+1) times the
largest stepwise normal overlap in any (k+1)-sample. -/
theorem sample_defect (hs : uniform s r) (hw : width s = n) (hn : finrank K V = n)
    (ha : n = r+a) (H : ι → Submodule K V) (hu : u.image H ⊆ s)
    (hj : h+2 < u.card) (hd : u.card * mass H u ≤ d) :
    n.choose (h+2) ≤ volume s (h+2) + d*(a+d)*n.choose h := by
  apply deficit hs hw hn ha ((loom_small H u).trans hd)
  apply (full_block hj H).trans
  exact iSup_le fun i => iSup_le fun hi => le_iSup_of_le i
    (le_iSup_of_le (hu hi) le_rfl)

end NullWindow
end
