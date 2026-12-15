import BilinearExplosion.AltCap

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable [FiniteDimensional K V]

lemma pick_peak (A : Submodule K (Bi K V)) (B : Bi K V) :
    ∃ C ∈ A, ∀ D ∈ A, rk (B+C+D) ≤ rk (B+C) := by
  let f (C : A) := rk (B+C.val)
  have h : Set.range f ⊆ Set.Iic (finrank K V) := by
    rintro _ ⟨C,rfl⟩
    exact LinearMap.finrank_range_le _
  obtain ⟨k,⟨C,rfl⟩,hk⟩ := (Set.finite_Iic (finrank K V) |>.subset h).exists_maximal
    (Set.range_nonempty _)
  refine ⟨C.val,C.2,fun D hD => ?_⟩
  rw [add_assoc]
  exact le_of_not_gt (fun H => (not_lt_of_ge (hk (show f (⟨C.val+D,A.add_mem C.2 hD⟩ : A) ∈ Set.range f from ⟨_,rfl⟩) H.le)) H)

/-- An affine space of alternating forms on an n-space with upper rank k
has dimension at most nk/2. The proof uses two hyperplanes through
different radical directions of a maximum-rank form. -/
theorem affine_rank_bound (A : Submodule K (Bi K V)) (B : Bi K V)
    (hA : ∀ C ∈ A, ZeroDiag C) (hB : ZeroDiag B)
    (hmax : ∀ C ∈ A, rk (B+C) ≤ r) :
    2*finrank K A ≤ finrank K V * r := by
  suffices ∀ n, finrank K V = n → 2*finrank K A ≤ n*r from this _ rfl
  intro n
  induction n generalizing V with
  | zero =>
    intro hn
    have h := alt_cap A hA
    rw [hn] at h
    omega
  | succ n ih =>
    intro hn
    obtain ⟨C,hC,hp⟩ := pick_peak A B
    have he := hmax C hC
    by_cases hr : n ≤ rk (B+C)
    · have h := alt_cap A hA
      rw [hn] at h
      nlinarith
    obtain ⟨x,p,hx,hd⟩ := spoke_choice hA
      (B := B+C) (fun x => by simp [hB x,hA C hC x]) hp (by omega)
    let f := pull (LinearMap.ker p).subtype
    have hc := FactorialThreshold.image_cost (K := K) (V := Bi K V)
      (W := Bi K (LinearMap.ker p)) f A
    change _ + finrank K (spoke A p) = _ at hc
    have hh := hyperdim hx
    have hi := ih (A.map f) (f B) (by
      rintro _ ⟨D,hD,rfl⟩
      exact fun u => hA D hD u)
      (fun u => hB u) (by
        rintro _ ⟨D,hD,rfl⟩
        rw [←map_add]
        exact (pull_rank _ _).trans (hmax D hD)) (by omega)
    nlinarith

lemma pick_rank (A : Submodule K (Bi K V)) (B : Bi K V)
    (hA : ∀ C ∈ A, ZeroDiag C) (hB : ZeroDiag B) :
    ∃ C ∈ A, 2*finrank K A ≤ finrank K V * rk (B+C) := by
  obtain ⟨C,hC,hp⟩ := pick_peak A B
  refine ⟨C,hC,affine_rank_bound A B hA hB ?_⟩
  intro D hD
  have h := hp (D-C) (Submodule.sub_mem (R := K) (M := Bi K V) A hD hC)
  rwa [show B+C+(D-C)=B+D by abel] at h


end BilinearExplosion
end
