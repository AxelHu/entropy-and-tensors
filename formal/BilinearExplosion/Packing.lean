import BilinearExplosion.AffineRank

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable {T : Type} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [FiniteDimensional K V]

set_option maxHeartbeats 1200000 in
lemma cost_one (f : T →ₗ[K] Bi K X) (A : Submodule K T) :
    finrank K (A.map f) + finrank K ↥(A ⊓ f.ker) = finrank K A :=
  FactorialThreshold.image_cost (K := K) (V := T) (W := Bi K X) f A

set_option maxHeartbeats 800000 in
lemma pack (S : ι → Submodule K V) (F : ∀ i, T →ₗ[K] Bi K (S i))
    (hF : ∀ i u, ZeroDiag (F i u)) (s : Finset ι)
    (A : Submodule K T) (h : ∀ x ∈ A, (∀ i ∈ s, F i x = 0) → x = 0)
    (y : T) : ∃ z ∈ A, 2*finrank K A ≤ ∑ i ∈ s, finrank K (S i) * rk (F i (y+z)) := by
  induction s using Finset.induction_on generalizing A y with
  | empty =>
    have h0 : A = ⊥ := by
      refine le_bot_iff.mp ?_
      intro x hx
      rw [Submodule.mem_bot]
      exact h x hx (by simp)
    exact ⟨0,A.zero_mem,by simp [h0]⟩
  | @insert i s hi ih =>
    have ha : ∀ C ∈ A.map (F i), ZeroDiag C := by
      rintro _ ⟨x,_,rfl⟩
      exact hF i x
    obtain ⟨_,⟨v,hv,rfl⟩,hr⟩ := pick_rank _ (F i y) ha (hF i y)
    let B := A ⊓ LinearMap.ker (F i)
    have hb : ∀ x ∈ B, (∀ j ∈ s, F j x = 0) → x = 0 := by
      intro x hx hh
      apply h x hx.1
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hx.2
      exact hh j hj
    obtain ⟨w,hw,he⟩ := ih B hb (y+v)
    have hd : finrank K (A.map (F i)) + finrank K B = finrank K A :=
      cost_one (F i) A
    refine ⟨v+w,A.add_mem hv hw.1,?_⟩
    rw [sum_insert hi,←add_assoc]
    have hFv : F i (y + v + w) = F i y + F i v := by
      rw [map_add,map_add,LinearMap.mem_ker.mp hw.2,add_zero]
    rw [hFv]
    omega

lemma compress_rank (S : ι → Submodule K V) (F : ι → T →ₗ[K] Bi K V)
    (hF : ∀ i u, ZeroDiag (F i u)) (s : Finset ι) (A : Submodule K T)
    (h : ∀ x ∈ A, (∀ i ∈ s, pull (S i).subtype (F i x) = 0) → x = 0) :
    ∃ z ∈ A, 2*finrank K A ≤
      ∑ i ∈ s, finrank K (S i) * min (finrank K (S i)) (rk (F i z)) := by
  let G (i : ι) := (pull (S i).subtype).comp (F i)
  obtain ⟨z,hz,he⟩ := pack S G (fun i u x => hF i u x) s A h 0
  rw [zero_add] at he
  refine ⟨z,hz,he.trans (sum_le_sum (fun i _ => Nat.mul_le_mul_left _ ?_))⟩
  exact le_min (LinearMap.finrank_range_le _) (pull_rank _ _)


end BilinearExplosion
end
