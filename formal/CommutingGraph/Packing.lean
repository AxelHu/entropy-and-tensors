import CommutingGraph.Balls

/-! A packing argument for a subgroup of bounded conjugacy classes. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

def shifts (A : Finset H) : Subgroup H where
  carrier := {x | ∀ y ∈ A, x*y ∈ A ∧ x⁻¹*y ∈ A}
  one_mem' := by intro y hy;simpa
  mul_mem' {x y} hx hy := by
    intro z hz
    rw [mul_assoc,mul_inv_rev,mul_assoc]
    exact ⟨(hx _ (hy z hz).1).1,(hy _ (hx z hz).2).2⟩
  inv_mem' hx := by
    intro z hz
    rw [inv_inv]
    exact (hx z hz).symm

variable {r n : ℕ}

lemma growth (hr : 0 < r) (z : H) (hz : z ∈ ball H (r^(n+1+1)))
    (ho : z ∉ ball H (r^(n+1))) :
    (ball H (r^n)).card + (ball H r).card ≤ (ball H (r^(n+1+1+1))).card := by
  let X := (ball H r).image (fun x => z*x)
  have hd : Disjoint (ball H (r^n)) X := by
    refine Finset.disjoint_left.mpr fun a h₁ h₂ => ho ?_
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h₂
    simpa only [mul_inv_cancel_right,pow_succ] using ball_mul h₁ (ball_inv hx)
  have hs : X ⊆ ball H (r^(n+1+1+1)) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    rw [pow_succ]
    exact ball_mul hz hx
  have he : X.card = (ball H r).card := Finset.card_image_of_injective _ (mul_right_injective z)
  rw [←he,←Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset (ball_mono (Nat.pow_le_pow_right hr (by omega))) hs)

lemma plateau (hr : 0 < r) (hc : Fintype.card H ≤ (ball H r).card * r) :
    ∃ n ≤ 3*r, ∀ x ∈ ball H r, ∀ y ∈ ball H (r^n), x*y ∈ ball H (r^n) := by
  by_contra h
  push Not at h
  have hg (k : ℕ) (hk : k ≤ r) : 1 + (ball H r).card * k ≤ (ball H (r^(3*k))).card := by
    induction k with
    | zero =>
      have hz : 0 < (ball H 1).card := Finset.card_pos.mpr ⟨1,ball_one (by decide)⟩
      simpa using hz
    | succ k ih =>
      obtain ⟨x,hx,y,hy,hxy⟩ := h (3*k+1) (by omega)
      have hz : x*y ∈ ball H (r^(3*k+1+1)) := by
        rw [pow_succ,mul_comm]
        exact ball_mul hx hy
      rw [Nat.mul_succ,Nat.mul_succ,←add_assoc,show 3*k+3 = 3*k+1+1+1 by omega]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (growth hr _ hz hxy)
  have hh := (hg r le_rfl).trans (Finset.card_le_univ _)
  omega

theorem pack (hr : 0 < r) (hc : Fintype.card H ≤ (ball H r).card * r) :
    ∃ A : Subgroup H, A.index ≤ r ∧ ∀ x ∈ A, x ∈ ball H (r^(3*r)) := by
  obtain ⟨n,hn,h⟩ := plateau hr hc
  let A := shifts (ball H (r^n))
  have he : ball H r ⊆ cells A :=
    fun x hx => cells_mem.mpr fun y hy => ⟨h x hx y hy,h _ (ball_inv hx) y hy⟩
  refine ⟨A,?_,?_⟩
  · have hs := hc.trans (Nat.mul_le_mul_right r (Finset.card_le_card he))
    rw [cells_card,←Nat.card_eq_fintype_card,←A.index_mul_card,mul_comm (Nat.card A)] at hs
    exact Nat.le_of_mul_le_mul_right hs Nat.card_pos
  intro x hx
  apply ball_mono (Nat.pow_le_pow_right hr hn)
  simpa using (hx 1 (ball_one (Nat.pow_pos hr))).1

end CommutingGraph
