import SlidingPencil.Divisible

/-! A cut with cost proportional to the socle rank of a relative layer. -/
namespace MixedSubstitution
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


open SlidingPencil
variable [Finite X]

lemma prefix_cut (hp : p.Prime) {E C : Submodule ℤ X} {t n : ℕ}
    (hc : C ≤ E) (he : E ⊓ depth p t ⊥ ≤ C)
    (hn : ∀ x : X, p^n • x ∈ C) :
    ∃ D : Submodule ℤ X, E ⊓ depth p t D ≤ C ∧
      cod p D ≤ ((t:ℝ)+n) * soc p E C := by
  let H := C.map (scale p t)
  obtain ⟨D,_,hd,hk,hmax⟩ := power_max (E:=E) hp (le_top (a:=H)) t
  have eq : E ⊓ depth p t D = C := by
    rw [hk]
    apply le_antisymm _ (le_inf hc (show C ≤ depth p t H from fun x hx => ⟨x,hx,rfl⟩))
    intro x hx
    obtain ⟨y,hy,ey⟩ := mem_depth.mp hx.2
    have hyx : y-x ∈ C := he ⟨E.sub_mem (hc hy) hx.1,
      (show p^t • (y-x) = 0 by rw [smul_sub,show p^t • y = p^t • x from ey,sub_self])⟩
    simpa only [sub_sub_cancel] using C.sub_mem hy hyx
  let B := E ⊓ depth p 1 C
  have hm : ⊤ ⊓ depth p 1 D ≤ D ⊔ B.map (scale p t) := by
    intro x hx
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (hmax hx)
    refine Submodule.mem_sup.mpr ⟨a,ha,_,⟨b,⟨hb,?_⟩,rfl⟩,rfl⟩
    change p^1 • b ∈ C
    rw [← eq]
    refine ⟨E.nsmul_mem hb _,?_⟩
    have e := (depth p 1 D).sub_mem hx.2 (show a ∈ depth p 1 D from D.nsmul_mem ha _)
    rw [add_sub_cancel_left] at e
    change p^1 • (p^t • b) ∈ D at e
    change p^t • (p^1 • b) ∈ D
    rwa [smul_comm]
  have m := rk_ker B D (scale p t)
  have hB : B ⊓ D.comap (scale p t) = C := by
    have h : B ⊓ D.comap (scale p t) = (E ⊓ depth p t D) ⊓ depth p 1 C :=
      inf_right_comm _ _ _
    rw [h,eq,inf_eq_left.mpr (show C ≤ depth p 1 C from fun _ hx => C.nsmul_mem hx _)]
  have h : soc p ⊤ D ≤ soc p E C := by
    rw [rk,hB] at m
    unfold soc cod
    rw [← sub_div,← sub_div]
    apply div_mono_p
    change _ ≤ vol X - vol C - (vol X - vol B)
    linarith [mono hm]
  have hn' : (⊤ : Submodule ℤ X) ≤ depth p (t+n) D := by
    intro x _
    rw [mem_depth,pow_add,mul_smul]
    exact hd ⟨_,hn x,rfl⟩
  have hb := (soc_cost (p:=p) (le_top (a:=D)) (t+n)).trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [inf_eq_left.mpr hn',cod_top,sub_zero,Nat.cast_add] at hb
  exact ⟨D,eq.le,hb⟩

end
end MixedSubstitution
