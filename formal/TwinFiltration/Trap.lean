import TwinFiltration.Trim

/-! Intercept an active subgroup, paying relative to a fixed base.
The subgroup sent to the power kernel can be much smaller than the base. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable [Finite X]

lemma trap (hp : p.Prime) {E R M U : Submodule ℤ X} {k n : ℕ}
    (hm : M ≤ R) (hk : M ≤ depth p k U)
    (ht : E ⊓ R ⊓ depth p k ⊥ ≤ M)
    (hn : ∀ x ∈ U, p^n • x ∈ (E ⊓ M : Submodule ℤ X).map (scale p k)) :
    ∃ K ≤ U, E ⊓ R ⊓ depth p k K ≤ M ∧
      cod p K - cod p U ≤ n * soc p R M := by
  let H := (E ⊓ M : Submodule ℤ X).map (scale p k)
  have hu : H ≤ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact hk hx.2
  obtain ⟨K,ku,hh,eq,hmax⟩ := power_max (E:=E ⊓ R) hp hu k
  have ent : E ⊓ R ⊓ depth p k K ≤ M := by
    rw [eq]
    intro x hx
    obtain ⟨y,hy,ey⟩ := mem_depth.mp hx.2
    have hd : y-x ∈ M := ht
      ⟨⟨E.sub_mem hy.1 hx.1.1,R.sub_mem (hm hy.2) hx.1.2⟩,
        show p^k • (y-x) = 0 by rw [smul_sub,show p^k • y = p^k • x from ey,sub_self]⟩
    simpa only [sub_sub_cancel] using M.sub_mem hy.2 hd
  refine ⟨K,ku,ent,?_⟩
  let B := E ⊓ R ⊓ depth p 1 M
  have hmax' : U ⊓ depth p 1 K ≤ K ⊔ B.map (scale p k) := by
    intro x hx
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (hmax hx)
    refine Submodule.mem_sup.mpr ⟨a,ha,_,⟨b,⟨hb,?_⟩,rfl⟩,rfl⟩
    have hd := (depth p 1 K).sub_mem hx.2 (show a ∈ depth p 1 K from K.nsmul_mem ha _)
    rw [add_sub_cancel_left] at hd
    exact ent ⟨(E ⊓ R : Submodule ℤ X).nsmul_mem hb (p^1),
      (show p^k • (p^1 • b) ∈ K by rw [smul_comm];exact hd)⟩
  have h : soc p U K ≤ soc p R M := by
    have eq' : B ⊓ K.comap (scale p k) = E ⊓ M := by
      apply le_antisymm
      · exact fun _ hx => ⟨hx.1.1.1,ent ⟨hx.1.1,hx.2⟩⟩
      · exact fun x hx => ⟨⟨⟨hx.1,hm hx.2⟩,M.nsmul_mem hx.2 _⟩,hh ⟨x,hx,rfl⟩⟩
    have g := rk_ker B K (scale p k)
    rw [rk,eq'] at g
    have me : M ≤ R ⊓ depth p 1 M := le_inf hm (fun _ hx => M.nsmul_mem hx _)
    have f : E ⊓ M = E ⊓ (R ⊓ depth p 1 M) ⊓ M := by rw [inf_assoc,inf_eq_right.mpr me]
    have m := modulus (E ⊓ (R ⊓ depth p 1 M)) M
    rw [←f,←inf_assoc] at m
    have s : B ⊔ M ≤ R ⊓ depth p 1 M :=
      sup_le (le_inf (inf_le_left.trans inf_le_right) inf_le_right) me
    rw [soc,soc,cod,cod,cod,cod,← sub_div,←sub_div]
    apply div_mono_p
    change vol (B ⊔ M : Submodule ℤ X) + vol (E ⊓ M : Submodule ℤ X) = vol B + vol M at m
    linarith [mono hmax',mono s]
  have b := (soc_cost (p:=p) ku n).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))
  have hn' : U ≤ depth p n K := fun x hx => hh (hn x hx)
  rwa [inf_eq_left.mpr hn'] at b

end
end TwinFiltration
