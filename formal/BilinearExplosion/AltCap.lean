import BilinearExplosion.SpokeChoice

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable [FiniteDimensional K V]
lemma pull_rank (f : X →ₗ[K] V) (B : Bi K V) : rk (pull f B) ≤ rk B := by
  let L := f.dualMap
  have h : LinearMap.range (pull f B) ≤ (LinearMap.range B).map L := by
    rintro _ ⟨x,rfl⟩
    exact ⟨B (f x), ⟨f x,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

lemma zero_top (h : finrank K V = 0) :
    finrank K (Bi K V) = 0 := by
  haveI := finrank_zero_iff.mp h
  exact finrank_zero_of_subsingleton

lemma alt_cap (A : Submodule K (Bi K V)) (hA : ∀ C ∈ A, ZeroDiag C) :
    2*finrank K A + finrank K V ≤ finrank K V * finrank K V := by
  suffices ∀ n, finrank K V = n → 2*finrank K A + n ≤ n*n from this _ rfl
  intro n
  induction n generalizing V with
  | zero =>
    intro hn
    have hh := A.finrank_le
    rw [zero_top hn] at hh
    omega
  | succ n ih =>
    intro hn
    obtain ⟨x,p,hx⟩ := row_single (K := K) (V := V) (by omega)
    let f := pull (LinearMap.ker p).subtype
    have hc := FactorialThreshold.image_cost (K := K) (V := Bi K V)
      (W := Bi K (LinearMap.ker p)) f A
    change _ + finrank K (spoke A p) = _ at hc
    have hh := hyperdim hx
    have hd := spoke_bound hA hx
    have he := ih (A.map f) (by
      rintro _ ⟨C,hC,rfl⟩
      exact fun u => hA C hC u) (by omega)
    nlinarith


end BilinearExplosion
end
