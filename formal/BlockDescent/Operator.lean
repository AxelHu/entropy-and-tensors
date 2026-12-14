import BlockDescent.Union

/-! Rectangular arrays of a finite additive family. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {I J D : Type*} [Fintype I]

abbrev Probe (H A C : Type*) [AddCommGroup H] [AddCommGroup A] [AddCommGroup C] :=
  H →ₗ[ℤ] A →ₗ[ℤ] C

def act (F : Probe H A C) (w : J → I → H) : (I → A) →ₗ[ℤ] (J → C) where
  toFun x j := ∑ i, F (w j i) (x i)
  map_add' _ _ := by ext; simp [sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.smul_sum]

lemma act_apply (F : Probe H A C) (w : J → I → H) (x : I → A) (j : J) :
    act F w x j = ∑ i, F (w j i) (x i) := rfl

def Solves (F : Probe H A C) (w : J → I → H) := Injective (act F w)

lemma solves_iff (F : Probe H A C) (w : J → I → H) :
    Solves F w ↔ ∀ x : I → A, (∀ j, ∑ i, F (w j i) (x i) = 0) → ∀ i, x i = 0 := by
  constructor
  · intro h x hx
    exact congrFun (h ((funext hx : act F w x = 0).trans (map_zero _).symm))
  · intro h x y he
    have hz : act F w (x-y) = 0 := by rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (funext (h _ (congrFun hz)))

lemma Solves.change {I' J' : Type*} [Fintype I']
    {F : Probe H A C} {w : J → I → H} (h : Solves F w)
    (e : I' ≃ I) (f : J' ≃ J) : Solves F (fun j i => w (f j) (e i)) := by
  rw [solves_iff] at *
  intro x hx i
  have ker (j : J) : ∑ u, F (w j u) (x (e.symm u)) = 0 := by
    rw [←e.sum_comp]
    simpa using hx (f.symm j)
  simpa using h (fun u => x (e.symm u)) ker (e i)

def repeatArray (D : Type*) [DecidableEq D] (w : J → I → H) :
    D × J → D × I → H :=
  fun j i => if i.1 = j.1 then w j.2 i.2 else 0

lemma Solves.copy [Fintype D] [DecidableEq D] {F : Probe H A C} {w : J → I → H}
    (h : Solves F w) : Solves F (repeatArray D w) := by
  rw [solves_iff] at *
  rintro x hx ⟨d,i⟩
  apply h (fun u => x (d,u)) _ i
  intro j
  have z := hx (d,j)
  rw [Fintype.sum_prod_type,sum_eq_single d] at z
  · simpa [repeatArray] using z
  · intro a _ ha
    simp [repeatArray,ha]
  · simp

end
end BlockDescent
