import SlidingPencil.Window
import LayerPacking.Boxes

/-! Slide backwards through overlapping windows. Keep two pairs of labels,
interchanged at each step, so that no projection is run backwards. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
  {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z} {T : Tri X Y Z W}
  {k h d M : ℕ}

lemma slide (hp : p.Prime) (hY : Primary p Y) (hZ : Primary p Z)
    (hz : BoxZero T U V L) (hd : 0 < d) (he : d = k*h)
    (hB : (2*(M:ℝ)+2)*(cod p V + cod p L) < 2^h)
    (s j : ℕ) (hj : M ≤ s+j) :
    ∃ K ≤ V, ∃ N ≤ L, ∃ A ≤ V, ∃ B ≤ L,
      k * (cod p K + cod p N + (cod p A + cod p B) - 2*(cod p V + cod p L)) ≤
        (h * (6*(M:ℝ))) * (tally p V L K N s + tally p V L A B (s+d)) ∧
      ∀ t, s+d ≤ t → t ≤ M → ∀ x ∈ depth p (t-2*d) U,
        ∀ y ∈ depth p t (K ⊓ A), ∀ z ∈ depth p t (N ⊓ B), p^t • T x y z = 0 := by
  induction j generalizing s with
  | zero =>
    refine ⟨V,le_rfl,L,le_rfl,V,le_rfl,L,le_rfl,?_,by intros;omega⟩
    rw [←two_mul,sub_self,mul_zero]
    exact mul_nonneg (by positivity) (add_nonneg (tally_nonneg _) (tally_nonneg _))
  | succ j ih =>
    by_cases ha : s+d ≤ M
    · obtain ⟨A,hA,B,hB',K,hK,N,hN,c,e⟩ := ih (s+d) (by omega)
      let F := T.domRestrict (depth p s U)
      let J := Finset.Icc (s+d) (s+d+d)
      have hc : 0 ≤ cod p V + cod p L := add_nonneg (cod_nonneg _) (cod_nonneg _)
      have hu : 2*(cod p V + cod p L) < 2^h :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ 2*(M:ℝ)+2) hc) hB
      have hi : J.card*(cod p V + cod p L) < 2^h := by
        apply lt_of_le_of_lt _ hB
        apply mul_le_mul_of_nonneg_right _ hc
        have hm : J.card ≤ 2*M+2 := by
          rw [show J = Finset.Icc (s+d) (s+d+d) from rfl,Nat.card_Icc];omega
        exact_mod_cast hm
      have hv : ∀ x, ∀ y ∈ V, ∀ z ∈ L, p^s • F x y z = 0 := by
        intro x y hy z hL
        have hx := hz _ (mem_depth.mp x.property) y hy z hL
        simpa only [F,LinearMap.domRestrict_apply,map_nsmul,LinearMap.smul_apply] using hx
      obtain ⟨K',hK',N',hN',cp,ep⟩ := window (k:=k) hp hY hZ F hK hN hv hu
        (n:=s+d+d) (by omega) J (fun t ht => by
          rw [←he];exact Finset.mem_Icc.mp ht) hi
      refine ⟨K',hK'.trans hK,N',hN'.trans hN,A,hA,B,hB',?_,?_⟩
      · have ht := tally_mono (p:=p) (V:=V) (U:=L) hK' hN' (show s ≤ s+d+d by omega)
        have hg : 2*((s+(s+d+d):ℕ):ℝ) ≤ 6*M := by
          exact_mod_cast (show 2*(s+(s+d+d)) ≤ 6*M by omega)
        have hw := cp.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) (sub_nonneg.mpr ht))
        linarith
      intro t ht hm x hx y hy z hL
      have hy' := mem_depth.mp hy
      have hz' := mem_depth.mp hL
      by_cases ht' : s+d+d ≤ t
      · exact e t ht' hm x hx y (mem_depth.mpr ⟨hy'.2,hK' hy'.1⟩)
          z (mem_depth.mpr ⟨hz'.2,hN' hz'.1⟩)
      exact ep t (Finset.mem_Icc.mpr ⟨ht,by omega⟩) y hy'.1 z hz'.1
        ⟨x,depth_incr U (by omega : t-2*d ≤ s) hx⟩
    refine ⟨V,le_rfl,L,le_rfl,V,le_rfl,L,le_rfl,?_,by intros;omega⟩
    rw [←two_mul,sub_self,mul_zero]
    exact mul_nonneg (by positivity) (add_nonneg (tally_nonneg _) (tally_nonneg _))

end
end SlidingPencil
