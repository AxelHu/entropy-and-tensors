import MixedSubstitution.Combine
import MixedSubstitution.HighSlot

/-! A width-eight band: two fine-grid slots and one coarse-grid slot. -/
namespace MixedSubstitution
open BiasCompression LayerPacking Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

/-- Interface of the one-slot construction. -/
def SlotBudget (p : ℕ) (U : Submodule ℤ X) : Prop :=
  ∀ v m : ℕ, 1 ≤ v → v^3 = m →
    ∃ I : Submodule ℤ X, cod p I ≤ 2048 * (v:ℝ) * cod p U ∧
      ∀ t : ℕ, 4*m ≤ t → t < 32*m → ∀ x : X, p^t • x ∈ I →
      Pieces p t v (v^2) (depth p m U) x

lemma octave (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    (hz : BoxZero T U V L) (ux : SlotBudget p U) (uy : SlotBudget p V)
    {B : ℕ} (c : cod p U + cod p V + cod p L ≤ B) {v m : ℕ}
    (hv : 5 ≤ v) (hm : v^3 = m) {h : ℕ} (hh : (B:ℝ)^2 < (2:ℝ)^h) :
    Cover p T (fun t => 4*m ≤ t ∧ t < 32*m ∧ t < B)
      ((12*(h:ℝ)+3+2112*v)*B) := by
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
  obtain ⟨F,G,hFG,eFG⟩ := family_cover hp hY hz (b:=B) (by linarith) J hj hh₁
  obtain ⟨P,hP,eP⟩ := short_short hp hz m
  obtain ⟨Q,hQ,eQ⟩ := short_short hp h₁ m
  obtain ⟨I,hI,eI⟩ := ux v m (by omega) hm
  obtain ⟨K,hK,eK⟩ := uy v m (by omega) hm
  have ew : (32*v)*v^2 = 32*m := by rw [← hm];ring
  obtain ⟨M,hM,eM⟩ := high_windows hp L ew.le
  refine ⟨(A ⊓ D) ⊓ (P ⊓ I),(E ⊓ F) ⊓ (Q ⊓ K),(C ⊓ G) ⊓ M,?_,?_⟩
  · push_cast at hM
    have h₃ := mul_le_mul_of_nonneg_left c (show 0 ≤ (v:ℝ) by positivity)
    have h₄ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) cu
    have h₅ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) cv
    linarith [cod_inf (p:=p) (A ⊓ D) (P ⊓ I),cod_inf (p:=p) A D,cod_inf (p:=p) P I,
      cod_inf (p:=p) (E ⊓ F) (Q ⊓ K),cod_inf (p:=p) E F,cod_inf (p:=p) Q K,
      cod_inf (p:=p) (C ⊓ G) M,cod_inf (p:=p) C G]
  · intro t ht x hx y hy z h₀
    obtain ⟨ht₁,ht₂,ht₃⟩ := ht
    have htJ : t ∈ J := Finset.mem_Ico.mpr ⟨ht₁,ht₃⟩
    have hw : 5*v^2 ≤ m := by
      rw [← hm, pow_succ v 2, mul_comm (v^2)]
      exact Nat.mul_le_mul_right _ hv
    rw [mem_depth] at hx hy h₀
    obtain ⟨c',hc',hz'⟩ := eM t (by rwa [ew]) z h₀.2
    have he : p^t • T x y (z-c') = 0 := by
      refine combine (by omega) (short_box hz (by omega))
        (eI t ht₁ ht₂ x hx.2.2) (eK t ht₁ ht₂ y hy.2.2) hz' ?_ ?_
      · intro a ha
        rw [map_sub,smul_sub,eFG t htJ y hy.1.2 z h₀.1.2 a ha]
        have e : p^t • T a y c' = 0 := eQ t ht₁ y hy.2.1 a ha c' hc'
        rw [e,sub_zero]
      · intro b hb
        have e : p^t • T x b z = 0 := eAC t htJ x hx.1.1 z h₀.1.1 b hb
        rw [map_sub,smul_sub,e,eP t ht₁ x hx.2.1 b hb c' hc',sub_zero]
    have e : p^t • T x y c' = 0 := eDE t htJ x hx.1.2 y hy.1.1 c' hc'
    simpa only [map_sub,smul_sub,e,sub_zero] using he


end
end MixedSubstitution
