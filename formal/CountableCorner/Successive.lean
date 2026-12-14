import CountableCorner.Retract

/-! A decreasing sequence of projections discarding one cyclic at a time. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

variable {A : Type u} [AddCommGroup A] [Module R A]

namespace RegularOn

structure Proj (e : R) (A : Type u) [AddCommGroup A] [Module R A] where
  L : A →ₗ[R] A
  fixed : ∀ x, e • L x = L x
  idem : ∀ x, L (L x) = L x

lemma next (h : RegularOn e) (k : Paste R) (p : CP R A) (x : A) (P : Proj e A) :
    ∃ Q : Proj e A, Q.L (P.L x) = 0 ∧
      ∀ y, P.L (Q.L y) = Q.L y ∧ Q.L (P.L y) = Q.L y ∧ P.L y - Q.L y ∈ R ∙ P.L x := by
  obtain ⟨D,g,w⟩ := h.retract k p (P.fixed x)
  let U := P.L - D.comp P.L
  have u (y : A) : U y = P.L y - D (P.L y) := rfl
  have a (y : A) : P.L (U y) = U y := by
    rw [u,map_sub,P.idem]
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (w (P.L y))
    rw [←hr,map_smul,P.idem]
  have b (y : A) : U (P.L y) = U y := by rw [u,u y,P.idem]
  have c (y : A) : U (U y) = U y := by
    rw [u (U y),a,sub_eq_self,u,map_sub]
    have l : D (D (P.L y)) = D (P.L y) := by
      obtain ⟨r,hr⟩ := mem_span_singleton.mp (w (P.L y))
      rw [←hr,map_smul,g]
    rw [l,sub_self]
  refine ⟨⟨U,fun y => by simpa only [a] using P.fixed (U y),c⟩,?_,fun y => ⟨a y,b y,?_⟩⟩
  · change U (P.L x) = 0
    rw [b,u,g,sub_self]
  change P.L y - U y ∈ _
  rw [u,sub_sub_cancel]
  exact w _

lemma system (h : RegularOn e) (k : Paste R) (p : CP R A) (c : ℕ → A) :
    ∃ P : ℕ → Proj e A, (P 0).L = e • LinearMap.id ∧
      (∀ i, (P (i+1)).L ((P i).L (c i)) = 0) ∧
      ∀ i y, (P i).L ((P (i+1)).L y) = (P (i+1)).L y ∧
        (P (i+1)).L ((P i).L y) = (P (i+1)).L y ∧
        (P i).L y - (P (i+1)).L y ∈ R ∙ (P i).L (c i) := by
  choose step hstep using fun i Q => h.next k p (c i) Q
  have id (x : A) : e • e • x = e • x := by rw [←mul_smul,h.square]
  let P : ℕ → Proj e A := Nat.rec ⟨e • LinearMap.id,id,id⟩ step
  exact ⟨P,rfl,fun i => (hstep i (P i)).1,fun i => (hstep i (P i)).2⟩

end RegularOn
end
end CountableCorner
