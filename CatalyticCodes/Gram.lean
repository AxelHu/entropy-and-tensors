import CatalyticCodes.Exchange
import Mathlib.GroupTheory.OrderOfElement

/-!
An isometry natural in both input groups, eliminating the need to divide
by two. The two input groups may be a group and its character group.
-/
namespace CatalyticCodes

variable {A D R : Type*} [AddCommGroup A] [AddCommGroup D] [AddCommGroup R]
  (B : A →+ D →+ R)

def pair9 (x : Nine A) (y : Nine D) :=
  B x.1 y.1 + pair4 B x.2.1 y.2.1 + pair4 B x.2.2 y.2.2

def twist (y : Nine D) : Nine D := (y.1,y.2.2,y.2.1)

omit [AddCommGroup D] in
@[simp] theorem twist_twice (y : Nine D) : twist (twist y) = y := rfl

theorem rung (w u v : A) (z i j : D) :
    B (w+u) (z+i) + B (w-v) (z-j) - B (w+u-v) (z+i-j) =
      B w z + B u j + B v i := by
  simp only [map_add,map_sub,AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
  abel

set_option maxHeartbeats 1800000 in
theorem gram (s : Coeff) (hs : s.Good D) (x : Nine A) (y : Nine D) :
    pair9 B (change s x) (change s y) = pair9 B x (twist y) := by
  rcases x with ⟨w,⟨a,b,c,d⟩,⟨i,j,k,l⟩⟩
  rcases y with ⟨z,⟨e,g,h,r⟩,⟨m,n,o,p⟩⟩
  simp only [change,pair9,anti s hs]
  simp only [ladder,pre,twist,pair4,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    sub_add_eq_add_sub]
  have h1 := rung B w a i z e m
  have h2 := rung B (w+a) b j (z+e) g n
  have h3 := rung B (w+a+b) c k (z+e+g) h o
  have h4 := rung B (w+a+b+c) d l (z+e+g+h) r p
  have H := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) (congrArg₂ (· + ·) h3 h4)
  dsimp only at H
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr H]
  abel

theorem change_add (s : Coeff) (x y : Nine A) :
    change s (x+y) = change s x + change s y := by
  have hl : ladder (x+y) = ladder x + ladder y := by
    ext <;> simp [ladder,pre] <;> abel
  simp only [change,hl,Prod.fst_add,Prod.snd_add,s.rot_add,Prod.mk_add_mk]

theorem available (A D : Type*) [AddCommGroup A] [AddCommGroup D] [Fintype A] [Fintype D] :
    ∃ s : Coeff, s.Good A ∧ s.Good D := by
  obtain ⟨s,h⟩ := Coeff.exist_norm (Fintype.card A * Fintype.card D)
    (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  refine ⟨s,s.good_of_ann h ?_,s.good_of_ann h ?_⟩
  · intro x; rw [mul_comm,mul_smul,card_nsmul_eq_zero,smul_zero]
  · intro x; rw [mul_smul,card_nsmul_eq_zero,smul_zero]

end CatalyticCodes
