import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
Odd-cycle rigidity of the edge cross-ratios. Pairings take values
in any additive abelian group (e.g. the phases, in additive notation).
-/

namespace CatalyticCodes
variable {I A D R : Type*} [AddCommGroup A] [AddCommGroup D] [AddCommGroup R]

def OddWalk (n : I → I) (base : I) :=
  ∀ j : I, ∃ k : ℕ, (n ∘ n)^[k] base = j

theorem pentagon : OddWalk (fun i : Fin 5 => i+1) 0 := by
  intro j
  fin_cases j
  · exact ⟨0,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨2,rfl⟩

theorem walk_constant {n : I → I} {o : I} (walk : OddWalk n o)
    {E : Type*} (f : I → E) (step : ∀ i, f (n (n i)) = f i) (i : I) :
    f i = f o := by
  obtain ⟨k,rfl⟩ := walk i
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.comp_apply,step,ih]

theorem cancel_weights (B : D →+ D →+ R) (C : A →+ A →+ R)
    (f g : A → D) (p q : A → R)
    (h : ∀ x y, C x y = B (f x) (g y) + p x + q y) (x y : A) :
    C x y = B (f x - f 0) (g y - g 0) := by
  have e0 := h 0 0
  have e1 := h x 0
  have e2 := h 0 y
  simp only [map_zero,AddMonoidHom.zero_apply] at e0 e1 e2
  rw [h,map_sub B,AddMonoidHom.sub_apply,map_sub,map_sub]
  apply sub_eq_zero.mp
  calc
    _ = (B (f x) (g 0) + p x + q 0) + (B (f 0) (g y) + p 0 + q y) -
      (B (f 0) (g 0) + p 0 + q 0) := by abel
    _ = 0 := by rw [← e1,← e2,← e0]; simp

theorem rigidity {n : I → I} {o : I} (walk : OddWalk n o)
    (B : D →+ D →+ R) (C : A →+ A →+ R) (inj : Function.Injective B)
    (symm : ∀ x y, B x y = B y x) (symm' : ∀ x y, C x y = C y x)
    (f : I → A → D) (bij : ∀ i, Function.Bijective (f i))
    (edge : ∀ i x y, B (f i x) (f (n i) y) = C x y) :
    ∃ e : A ≃+ D, (∀ i x, f i x = e x) ∧ ∀ x y, B (e x) (e y) = C x y := by
  have st (i : I) : f (n (n i)) = f i := by
    funext x
    apply inj
    ext d
    obtain ⟨y,rfl⟩ := (bij (n i)).2 d
    rw [symm,edge,edge,symm']
  have u := walk_constant walk f st
  have he (x y : A) : B (f o x) (f o y) = C x y := by
    simpa only [u (n o)] using edge o x y
  have add (x y : A) : f o (x+y) = f o x + f o y := by
    apply inj
    ext d
    obtain ⟨z,rfl⟩ := (bij o).2 d
    rw [he,map_add B,AddMonoidHom.add_apply,he,he,map_add,AddMonoidHom.add_apply]
  exact ⟨⟨Equiv.ofBijective (f o) (bij o),add⟩,fun i x => congrFun (u i) x,he⟩

end CatalyticCodes
