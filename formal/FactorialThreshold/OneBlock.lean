import FactorialThreshold.PullWitness

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable [Finite K] {u g : ℕ}

lemma one_block (hr : uniform s r) (hn : s.Nonempty) (hh : 0 < h)
    (hu : u ≤ r) (hp : 0 < r) (hg : 0 < g) :
    s.card ≤ Nat.card K ^ ((2*u+4)*finrank K V) ∨
    ∃ (S : Submodule K V) (J : Finset (Submodule K S)) (b : ℕ),
      cod S = u ∧ uniform J r ∧ J.Nonempty ∧
      s.card ≤ Nat.card K ^ ((b+4*g+4)*r)*J.card ∧
      ∀ z ⊆ J, z.Nonempty →
        ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ z.card + (2 + u/g) ∧
          pressure z r (h+1) + h*b*(r-u).choose (h+1) ≤
          pressure t r (h+1) + r*((h+1)*u).choose (h+1) := by
  obtain ⟨A,hA⟩ := hn
  rcases slab hr hA hu with h0|⟨S,t,hAS,hS,hts,hN,htn,hc⟩
  · exact Or.inl h0
  right
  have ht : uniform t r := fun H hH => hr H (hts hH)
  obtain ⟨b,hb,J,hJ,hJn,hT,hJc⟩ := ticket_class hS ht hc htn hg hu hp h
  refine ⟨S,J,b,hS,fun Y hY => uniform_cut ht hc Y (hJ hY),hJn,?_,?_⟩
  · refine (hN.trans (Nat.mul_le_mul_left _ hJc)).trans ?_
    rw [←mul_assoc,←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.card_pos (by nlinarith only [hu,hp]))
  intro z hz hzn
  obtain ⟨w,hw,e⟩ := pull_witness hS ht hc hAS (hr A hA) hh hb (hz.trans hJ) hzn
    (fun Y hY => hT Y (hz hY))
  exact ⟨w,hw.trans (insert_subset hA hts),e⟩


end FactorialThreshold
end
