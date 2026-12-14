import SlidingPencil.Low
import LayerPacking.Complete

/-! Choose the crossover between sliding and fixed-ratio windows. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

lemma dyadic (n : ℕ) : n+1 ≤ (2:ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ];omega

lemma threshold {B n : ℕ} (h : B ≤ 2^(3*n)*(n+1)) :
    B ≤ (2:ℕ)^(4*n) ∧ (2*(B:ℝ)+2)*B < 2^(8*(n+1)) ∧
    (B:ℝ)^2 < 2^(8*(n+1)) := by
  have hB : B ≤ (2:ℕ)^(4*n) := calc
    _ ≤ 2^(3*n)*(n+1) := h
    _ ≤ 2^(3*n)*2^n := Nat.mul_le_mul_left _ (dyadic n)
    _ = _ := by rw [←pow_add,show 3*n+n=4*n by omega]
  have hg : (B:ℝ) ≤ 2^(4*n) := by exact_mod_cast hB
  have hl : (1:ℝ) ≤ 2^(4*n) := one_le_pow₀ (by norm_num)
  have hd : (2*(B:ℝ)+2)*B < 2^(8*(n+1)) := by
    apply lt_of_le_of_lt (mul_le_mul (by linarith : 2*(B:ℝ)+2 ≤ 4*2^(4*n)) hg
      (by positivity) (by positivity))
    rw [mul_assoc,←pow_add,show 4*n+4*n=8*n by omega,show 8*(n+1)=8*n+8 by omega,pow_add]
    linarith [show 0 < (2:ℝ)^(8*n) by positivity]
  exact ⟨hB,hd,by nlinarith [Nat.cast_nonneg (α:=ℝ) B]⟩

lemma total_cost {B n : ℕ} (h : B ≤ 2^(3*n)*(n+1)) :
    58*((2^n:ℕ):ℝ)*((8*(n+1):ℕ):ℝ)*B +
      (((2*n:ℕ):ℝ)*((8*((8*(n+1):ℕ):ℝ)+5)*(B:ℝ)) +
        32*(B:ℝ)^2/2^(2*n) - 32*(B:ℝ)^2/2^(2*n+2*n)) ≤
    640*(B:ℝ)*2^n*(n+1) := by
  have hd : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast dyadic n
  have hb : (B:ℝ) ≤ 2^n*(n+1)*2^(2*n) := by
    rw [mul_right_comm,←pow_add,show n+2*n=3*n by omega]
    exact_mod_cast h
  have hl : 32*(B:ℝ)^2/2^(2*n) ≤ 32*B*2^n*(n+1) := by
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^(2*n))]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) B)]
  have hm := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (B:ℝ)*(n+1))
  push_cast
  linarith [show (0:ℝ) ≤ 32*(B:ℝ)^2/2^(2*n+2*n) by positivity,
    show (0:ℝ) ≤ B*n by positivity,show (0:ℝ) ≤ B*2^n*(n+1) by positivity,
    Nat.cast_nonneg (α:=ℝ) B]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

theorem primary (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y) (hZ : Primary p Z)
    (hz : BoxZero T U V L) {n : ℕ}
    (c : cod p U + cod p V + cod p L ≤ (2:ℝ)^(3*n)*(n+1)) :
    Cover p T (fun _ => True) (640*(cod p U + cod p V + cod p L)*2^n*(n+1)) := by
  obtain ⟨u,hu⟩ := integral_cod hp hX U
  obtain ⟨v,hv⟩ := integral_cod hp hY V
  obtain ⟨l,hl⟩ := integral_cod hp hZ L
  let B := u+v+l
  have he : cod p U + cod p V + cod p L = B := by simp [B,hu,hv,hl]
  rw [he] at c ⊢
  have h : B ≤ 2^(3*n)*(n+1) := by exact_mod_cast c
  obtain ⟨hB,h₁,h₂⟩ := threshold h
  let M := min (4*2^(2*n)) B
  have hM : M ≤ 4*(2^n)^2 := by rw [←pow_mul,Nat.mul_comm n];exact min_le_left _ _
  have hm : (M:ℝ) ≤ B := by exact_mod_cast min_le_right (4*2^(2*n)) B
  have hg : (2*(M:ℝ)+2)*B < 2^(8*(n+1)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h₁
  have ha := low hp hX hY hZ hz he.le (by positivity) (by positivity) hM hg
  have hb := high_cover hp hX hz he.le h₂ (2*n) (2*n)
  have hc := ha.join hb (R:=fun t => t < B) (by
    intro t ht
    change t ≤ min (4*2^(2*n)) B ∨ _
    rw [show 2*n+2*n=4*n by omega]
    omega) (total_cost h)
  obtain ⟨A,D,C,h',e⟩ := hc
  refine ⟨A,D,C,h',?_⟩
  intro t _ x hx y hy z he'
  rcases lt_or_ge t B with ht|ht
  · exact e _ ht _ hx _ hy _ he'
  exact after_budget hp hX hY hZ hz (he.le.trans (by exact_mod_cast ht)) _ _ _

#print axioms primary

end
end SlidingPencil
