import BilinearExplosion.Major

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

open Finset
open scoped Classical
variable {D : Finset ℝ} {n : ℝ → ℕ} {κ : ℝ → ℝ}
variable (p : Profile l β d s D n κ F b k K φ)
include p

lemma Profile.erase_one (hx : x ∈ D) (hc : l-(n x:ℝ) < 2*β) :
    D = {x} ∨ (β = 1 ∧ ∃ y ∈ D, x ≠ y ∧ D = {x,y} ∧ (n x:ℝ) = l-1 ∧ n y = 1) := by
  have he : (∑ y ∈ D.erase x, (n y:ℝ)) = l-(n x:ℝ) := by
    rw [←p.length]
    linarith only [sum_erase_add _ (fun y => (n y:ℝ)) hx]
  have ht : ∑ y ∈ D.erase x, n y < 2 := by
    have h : (∑ y ∈ D.erase x, (n y:ℝ)) < 2 := by
      rw [he]; rcases p.parity with a|a <;> linarith
    exact_mod_cast h
  have hb : #(D.erase x) ≤ ∑ y ∈ D.erase x, n y := by
    simpa using sum_le_sum (s:=D.erase x)
      (f:=fun _ => (1:ℕ)) (g:=n) (fun y hy => p.live y (mem_of_mem_erase hy))
  rcases Nat.eq_zero_or_pos #(D.erase x) with ha|ha
  · left
    simpa [card_eq_zero.mp ha] using (insert_erase hx).symm
  obtain ⟨y,hy⟩ := card_eq_one.mp (show #(D.erase x) = 1 by omega)
  have hxy : x ≠ y ∧ y ∈ D :=
    (mem_erase.mp (show y ∈ D.erase x by rw [hy]; simp)).imp_left Ne.symm
  have h₁ := p.live y hxy.2
  rw [hy,sum_singleton] at ht he
  have h₂ : n y = 1 := by omega
  rw [h₂,Nat.cast_one] at he
  exact Or.inr ⟨by rcases p.parity with h|h <;> linarith,y,hxy.2,hxy.1,
    by rw [←hy,insert_erase hx],by linarith,h₂⟩

theorem Profile.compress (hφ : best l β ≤ φ) :
    (∃ x, D = {x}) ∨
      (β = 1 ∧ ∃ x y, y < x ∧ D = {x,y} ∧
        (((n x:ℝ) = 1 ∧ (n y:ℝ) = l-1) ∨ ((n x:ℝ) = l-1 ∧ (n y:ℝ) = 1))) := by
  obtain ⟨x,hx,hh⟩ := p.major hφ
  rcases p.erase_one hx hh with h|⟨ha,y,_,hne,hs,h₁,h₂⟩
  · exact Or.inl ⟨x,h⟩
  have hy : (n y:ℝ) = 1 := by simp [h₂]
  right
  refine ⟨ha,?_⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨y,x,h,hs.trans (pair_comm x y),Or.inl ⟨hy,h₁⟩⟩
  exact ⟨x,y,h,hs,Or.inr ⟨h₁,hy⟩⟩


end BilinearExplosion.Peak
end
