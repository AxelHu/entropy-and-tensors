import SlidingPencil.Slack
import SlidingPencil.Slide

/-! From the sliding estimate to a simultaneous cover of all low layers. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
  {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z} {T : Tri X Y Z W}
  {k h M : ℕ} {B : ℝ}

theorem low (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y) (hZ : Primary p Z)
    (hz : BoxZero T U V L) (hb : cod p U + cod p V + cod p L ≤ B)
    (hk : 0 < k) (hh : 0 < h) (hm : M ≤ 4*k^2) (hc : (2*(M:ℝ)+2)*B < 2^h) :
    Cover p T (fun t => t ≤ M) (58 * (k:ℝ)*h*B) := by
  let d := k*h
  have hd : 0 < d := Nat.mul_pos hk hh
  have hu := cod_nonneg (p:=p) U
  have hv := cod_nonneg (p:=p) V
  have hl := cod_nonneg (p:=p) L
  have hB : 0 ≤ B := by linarith
  have he : (2*(M:ℝ)+2)*(cod p V + cod p L) < 2^h :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hc
  obtain ⟨K,_,N,_,A,_,C,_,cp,ep⟩ := slide hp hY hZ hz hd rfl he 0 M (by simp)
  obtain ⟨I,_,ci,ei⟩ := slack hp hX U (2*d)
  have cyz : cod p (K ⊓ A) + cod p (N ⊓ C) ≤ (2+48*d) * (cod p V + cod p L) := by
    have tl := add_le_add (tally_bound (p:=p) (V:=V) (U:=L) (K:=K) (L:=N) 0)
      (tally_bound (p:=p) (V:=V) (U:=L) (K:=A) (L:=C) (0+d))
    have hg : (M:ℝ) ≤ 4*(k:ℝ)^2 := by exact_mod_cast hm
    have ht := cp.trans (mul_le_mul_of_nonneg_left tl (by positivity))
    have h₁ := mul_le_mul_of_nonneg_left hg (by positivity :
      0 ≤ 12*(h:ℝ)*(cod p V + cod p L))
    have h₂ := mul_le_mul_of_nonneg_left
      (add_le_add (cod_inf (p:=p) K A) (cod_inf (p:=p) N C)) (Nat.cast_nonneg (α:=ℝ) k)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ))
    rw [show (d:ℝ) = k*(h:ℝ) by simp [d]]
    linarith
  have hw : Cover p T (fun t => 2*d ≤ t ∧ t ≤ M) ((2+48*(d:ℝ))*B) := by
    refine ⟨I,K ⊓ A,N ⊓ C,?_,?_⟩
    · push_cast at ci
      linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2+48*(d:ℝ)),
        mul_nonneg (Nat.cast_nonneg d) hu]
    intro t ht x hx y hy z hL
    obtain ⟨x',hx',e⟩ := ei t ht.1 _ hx
    calc
      p^t • T x y z = T (p^t • x) y z := by simp
      _ = T (p^t • x') y z := by rw [e]
      _ = 0 := by simpa using ep t (by omega) ht.2 x' hx' _ hy _ hL
  apply (low_cover hp hz hb (2*d)).join hw (by intros;omega)
  have hm' : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [Nat.cast_mul (m:=2),Nat.cast_ofNat, mul_assoc (58:ℝ),←Nat.cast_mul (α:=ℝ) k h]
  change 2 * (d:ℝ) * (4*B) + (2+48*d)*B ≤ 58*d*B
  linarith [mul_le_mul_of_nonneg_right hm' hB]

#print axioms low

end
end SlidingPencil
