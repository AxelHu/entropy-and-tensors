import ArityCost.Space

/-! Each color has a block of spare rows. We charge for obstructing
pivots, individually with either a left or a right echelon convention. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

def embed (i : Fin n) (p : ℕ) : (Rows m n → ℤ) →ₗ[ℤ] h.space p where
  toFun x := (0,fun j r => if i = j then (x r : Cyc p (2*(m*b))) else 0)
  map_add' x y := by
    apply Prod.ext
    · simp
    funext j r; by_cases a : i = j <;> simp [a]
  map_smul' c x := by
    apply Prod.ext
    · simp
    funext j r; by_cases a : i = j <;> simp [a,zsmul_eq_mul]

def side (f : Bool) (j r : Rows m n) : Prop := if f then j < r else r < j

def pivot (K : h.label p) (i : Fin n) (f : Bool) (r : Rows m n) : Prop :=
  ∃ x : Rows m n → ℤ, p^h.stair.test i • h.embed i p x ∈ K ∧
    ¬dv p 1 (x r) ∧ ∀ j, side f j r → dv p 1 (x j)

open scoped Classical in
def blocked (K : h.label p) (i : Fin n) (f : Bool) : Finset (Rows m n) :=
  univ.filter fun r => ¬h.pivot K i f r

variable (i : Fin n) (K : h.label p) (f : Bool)

omit [NeZero p] in
lemma all_zero (x : Rows m n → ℤ)
    (off : ∀ j, j ∉ h.blocked K i f → x j = 0)
    (a : p^h.stair.test i • h.embed i p x ∈ K) : ∀ j, dv p 1 (x j) := by
  classical
  by_contra! z
  let D := univ.filter (fun j => ¬dv p 1 (x j))
  have dn : D.Nonempty := by obtain ⟨j,g⟩ := z;exact ⟨j,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  have win : ∃ r ∈ D, ∀ j, side f j r → j ∉ D := by
    cases f
    · exact ⟨_, D.max'_mem dn,fun j e w => (not_lt_of_ge (D.le_max' j w)) e⟩
    exact ⟨_, D.min'_mem dn,fun j e w => (not_lt_of_ge (D.min'_le j w)) e⟩
  obtain ⟨r,hr,w⟩ := win
  have u := (mem_filter.mp hr).2
  have q : r ∈ h.blocked K i f := by
    by_contra g
    exact u ((off r g).symm ▸ dv.zero _ _)
  apply (mem_filter.mp q).2
  exact ⟨x,a,u,fun j e => Classical.byContradiction fun v => w j e (mem_filter.mpr ⟨mem_univ _,v⟩)⟩

omit [NeZero p] in
lemma cascade (x : Rows m n → ℤ)
    (off : ∀ j, j ∉ h.blocked K i f → x j = 0)
    (r : ℕ) (hx : p^r • h.embed i p x ∈ K) (l : L+r ≤ h.stair.test i) :
    ∀ j, dv p L (x j) := by
  induction L generalizing x r with
  | zero => exact fun _ => dv.base _ _
  | succ d ih =>
    have hx₁ : p^h.stair.test i • h.embed i p x ∈ K := by
      have a := K.smul_of_tower_mem (p^(h.stair.test i-r)) hx
      rwa [←mul_smul,←pow_add,Nat.sub_add_cancel (by omega : r ≤ h.stair.test i)] at a
    have y0 (j) : ∃ y : ℤ, x j = (p:ℤ)^1*y ∧ (j ∉ h.blocked K i f → y = 0) := by
      by_cases w : j ∈ h.blocked K i f
      · exact ⟨_,(h.all_zero i K f x off hx₁ j).split.choose_spec,fun g => (g w).elim⟩
      exact ⟨0,by simp [off j w],fun _ => rfl⟩
    choose y hy hz using y0
    have e : x = p • y := funext fun j => by
      rw [hy j,pow_one,Pi.smul_apply,nsmul_eq_mul]
    rw [e,map_nsmul,←mul_smul,←pow_succ] at hx
    have a := ih y hz (r+1) hx (by omega)
    intro j
    rw [hy j]
    simpa only [add_comm] using (a j).scale 1

lemma reserve : p^(m*b*(h.blocked K i f).card) ≤ Nat.card (h.space p ⧸ K) := by
  let I := h.blocked K i f
  let rep (z : I → Cyc p (m*b)) (r : Rows m n) : ℤ :=
    if e : r ∈ I then (z ⟨r,e⟩).val else 0
  let g := fun z => K.mkQ (h.embed i p (rep z))
  have inj : Injective g := by
    intro z w e
    have a : p^0 • h.embed i p (rep z-rep w) ∈ K := by
      rw [pow_zero,one_smul,map_sub]
      exact (Submodule.Quotient.eq K).mp e
    have off (j) (hj : j ∉ I) : (rep z - rep w) j = 0 := by simp [rep,hj]
    have d := h.cascade i K f _ off _ a (by simpa using h.stair.large i : m*b+0 ≤ h.stair.test i)
    funext j
    have w₀ := (dv.cast _).mpr (d j)
    rw [Pi.sub_apply,Int.cast_sub,sub_eq_zero] at w₀
    simpa [rep,j.property] using w₀
  have g₀ := Nat.card_le_card_of_injective g inj
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card,Fintype.card_coe,←pow_mul] at g₀
  exact g₀

end Scale

end
end ArityCost
