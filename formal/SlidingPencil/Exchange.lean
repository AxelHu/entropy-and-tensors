import SlidingPencil.Divisible
import SlidingPencil.Ceiling
import LayerPacking.Band

/-! In two different slots, trade d powers of divisibility against d extra
powers allowed in the order. Short inputs are removed by simultaneous pencils. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


lemma orthogonal (T : Tri X Y Z W) (x : X) {y : Y} {z : Z} {t d : ℕ}
    (h : ∃ a : Y, p^t • y = p^(t+d) • a)
    (e : p^(t+d) • z = 0) : T (p^t • x) y z = 0 := by
  obtain ⟨a,ha⟩ := h
  calc
    T (p^t • x) y z = T x (p^t • y) z := by simp
    _ = T x (p^(t+d) • a) z := by rw [ha]
    _ = T x a (p^(t+d) • z) := by simp
    _ = 0 := by rw [e,map_zero]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

lemma exchange (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
    (hz : BoxZero T U V L) {B : ℕ} (c : cod p U + cod p V + cod p L ≤ B)
    (d : ℕ) {h : ℕ} (hh : (B:ℝ)^2 < (2:ℝ)^h) :
    Cover p T (fun t => 4*d^2 ≤ t ∧ t < 16*d^2 ∧ t < B)
      ((8*(h:ℝ)+3+272*d)*B) := by
  let m := d^2
  have cu := cod_nonneg (p:=p) U
  have cv := cod_nonneg (p:=p) V
  have cl := cod_nonneg (p:=p) L
  let J := Finset.Ico (4*m) B
  have hh₁ : (J.card:ℝ) * B < (2:ℝ)^h := by
    have he : J.card ≤ B := by unfold J;rw [Nat.card_Ico];omega
    apply lt_of_le_of_lt _ hh
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)
  have hj : ∀ t ∈ J, 2*m ≤ t := fun _ ht => le_trans (by omega) (Finset.mem_Ico.mp ht).1
  have h₁ : BoxZero T.flip V U L := fun y hy x hx z h₀ => hz _ hx _ hy _ h₀
  have h₂ : BoxZero (rotate T) L U V := fun z h₀ x hx y hy => hz _ hx _ hy _ h₀
  obtain ⟨A,C,hAC,eAC⟩ := family_cover hp hX h₁ (b:=B) (by linarith) J hj hh₁
  obtain ⟨D,E,hDE,eDE⟩ := family_cover hp hX h₂ (b:=B) (by linarith) J hj hh₁
  obtain ⟨P,hP,eP⟩ := short_short hp hz m
  obtain ⟨Q,hQ,eQ⟩ := divisible hp hY V d
  obtain ⟨R,hR,eR⟩ := bounded hp L d
  refine ⟨(A ⊓ D) ⊓ P,E ⊓ Q,C ⊓ R,?_,?_⟩
  · have hi := mul_le_mul_of_nonneg_left (show cod p V + cod p L ≤ (B:ℝ) by linarith)
      (Nat.cast_nonneg (α:=ℝ) d)
    linarith [cod_inf (p:=p) (A ⊓ D) P,cod_inf (p:=p) A D,cod_inf (p:=p) E Q,
      cod_inf (p:=p) C R,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) cv]
  intro t ht x hx y hy z h₀
  obtain ⟨ht₁,ht₂,ht₃⟩ := ht
  have htJ : t ∈ J := Finset.mem_Ico.mpr ⟨ht₁,ht₃⟩
  rw [mem_depth] at hx hy h₀
  obtain ⟨y₀,hy₀,g⟩ := eQ t ht₂.le y hy.2
  obtain ⟨z₀,hz₀,k⟩ := eR t ht₂ z h₀.2
  exact cross_cancel T (n:=p^t) (x:=x) (y:=y) (z:=z) (y₀:=y₀) (z₀:=z₀)
    (eAC _ htJ _ hx.1.1 _ h₀.1 _ hy₀)
    (eDE _ htJ _ hx.1.2 _ hy.1 _ hz₀)
    (eP _ ht₁ _ hx.2 _ hy₀ _ hz₀)
    (orthogonal T _ g k)

#print axioms exchange
end
end SlidingPencil
