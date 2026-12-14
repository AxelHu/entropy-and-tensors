import MixedSubstitution.Octaves
import LayerPacking.Complete

/-! Sum the fine/coarse windows up to height 4·2^(3d), then pay
the complementary large-band price of LayerPacking. -/
namespace MixedSubstitution
open BiasCompression LayerPacking Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


private lemma absorb (d : ℕ) : 160*(d:ℝ)^2+28*d ≤ 192*2^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    by_cases h : d < 3
    · interval_cases d <;> norm_num
    have h' : (3:ℝ) ≤ d := by exact_mod_cast le_of_not_gt h
    rw [pow_succ (2:ℝ) d]
    push_cast at *
    nlinarith [sq_nonneg ((d:ℝ)-3)]

private lemma numerical {B d : ℕ} (hc : B ≤ 2^(4*d)) :
    ((d:ℝ)*((12*((8*d+1:ℕ):ℝ)+3)*B) + 2112*B*2^d) +
    ((d:ℝ)*((8*((8*d+1:ℕ):ℝ)+5)*B) + 32*(B:ℝ)^2/2^(3*d) -
      32*(B:ℝ)^2/2^(3*d+d)) ≤ 2500 * (B:ℝ) * 2^d := by
  have h : (B:ℝ) ≤ (2:ℝ)^d * 2^(3*d) := by
    rw [←pow_add,show d+3*d=4*d by omega]
    exact_mod_cast hc
  have e : 32*(B:ℝ)^2/2^(3*d) ≤ 32*B*2^d := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(3*d))]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) B)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right (absorb d) (Nat.cast_nonneg (α:=ℝ) B),
    show (0:ℝ) ≤ 32*(B:ℝ)^2/2^(3*d+d) by positivity,
    show (0:ℝ) ≤ B*2^d by positivity]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

lemma small_octaves (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    (hz : BoxZero T U V L) (ux : SlotBudget p U) (uy : SlotBudget p V)
    {B : ℕ} (c : cod p U + cod p V + cod p L ≤ B)
    {h : ℕ} (hh : (B:ℝ)^2 < (2:ℝ)^h) (d : ℕ) :
    Cover p T (fun t => t < 4*2^(3*d) ∧ t < B)
    ((d:ℝ)*((12*(h:ℝ)+3)*B)+2112*B*2^d) := by
  induction d with
  | zero =>
    apply (low_cover hp hz c 4).weaken
    · intro t ht; simpa using ht.1
    · norm_num; linarith [Nat.cast_nonneg (α:=ℝ) B]
  | succ d ih =>
    by_cases h' : d < 3
    · apply (low_cover hp hz c (4*2^(3*(d+1)))).weaken (fun _ ht => ht.1)
      have hb : (0:ℝ) ≤ B := by positivity
      have hhb : 0 ≤ (h:ℝ)*B := by positivity
      interval_cases d <;> norm_num <;> linarith
    have hv : 5 ≤ (2:ℕ)^d :=
      (show 5 ≤ (2:ℕ)^3 by decide).trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt h'))
    have hm : ((2:ℕ)^d)^3 = 2^(3*d) := by rw [←pow_mul,Nat.mul_comm d 3]
    apply ih.join (octave hp hX hY hz ux uy c hv hm hh)
    · intro t ht
      rw [show 3*d.succ = 3*d+3 by omega, pow_add] at ht
      norm_num at ht;omega
    · push_cast
      rw [pow_succ (2:ℝ) d]
      linarith

lemma up_to_budget (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    (hz : BoxZero T U V L) (ux : SlotBudget p U) (uy : SlotBudget p V) {d B : ℕ}
    (c : cod p U + cod p V + cod p L ≤ B) (hc : B ≤ 2^(4*d)) :
    Cover p T (fun t => t < B) (2500 * B * (2:ℝ)^d) := by
  have hh : (B:ℝ)^2 < (2:ℝ)^(8*d+1) := by
    have h : (B:ℝ) ≤ 2^(4*d) := by exact_mod_cast hc
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h 2)
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by omega)
  apply (small_octaves hp hX hY hz ux uy c hh d).join (high_cover hp hX hz c hh (3*d) d)
    _ (numerical hc)
  intro t ht
  rw [show 3*d+d=4*d by omega]
  omega

theorem all_depths (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y) (hZ : Primary p Z)
    (hz : BoxZero T U V L) (ux : SlotBudget p U) (uy : SlotBudget p V) {d : ℕ}
    (c : cod p U + cod p V + cod p L ≤ (2:ℝ)^(4*d)) :
    Cover p T (fun _ => True) (2500 * (cod p U + cod p V + cod p L) * (2:ℝ)^d) := by
  obtain ⟨u,hu⟩ := integral_cod hp hX U
  obtain ⟨v,hv⟩ := integral_cod hp hY V
  obtain ⟨l,hl⟩ := integral_cod hp hZ L
  let B := u+v+l
  have he : cod p U + cod p V + cod p L = B := by simp [B,hu,hv,hl]
  rw [he] at c ⊢
  have h : B ≤ 2^(4*d) := by exact_mod_cast c
  obtain ⟨A,D,C,h',e⟩ := up_to_budget hp hX hY hz ux uy he.le h
  refine ⟨A,D,C,h',?_⟩
  intro t _ x hx y hy z he'
  rcases lt_or_ge t B with ht|ht
  · exact e _ ht _ hx _ hy _ he'
  exact after_budget hp hX hY hZ hz (he.le.trans (by exact_mod_cast ht)) _ _ _


end
end MixedSubstitution
