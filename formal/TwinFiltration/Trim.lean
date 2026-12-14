import MixedSubstitution.RelativeRank

/-! Trim a restriction by keeping only the long elementary factors.
The argument uses maximal disjointness, not the structure theorem. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable [Finite X]

lemma trim (hp : p.Prime) (R L : Submodule ℤ X) (j : ℕ) :
    ∃ M ≤ R, R ⊓ L ≤ M ∧ M ≤ depth p j L ∧
      ((j:ℝ)+1) * soc p R M ≤ cod p M - cod p R := by
  obtain ⟨M,hm,hl,e,g⟩ := power_max (E:=R) hp
    (inf_le_left (a:=R) (b:=L)) j
  have hj : M ≤ depth p j L := by
    intro x hx
    have r : x ∈ R ⊓ depth p j M := ⟨hm hx,M.nsmul_mem hx _⟩
    rw [e] at r
    exact (mem_depth.mp r.2).2
  refine ⟨M,hm,hl,hj,?_⟩
  let B := R ⊓ depth p (j+1) M
  have h : R ⊓ depth p 1 M ≤ M ⊔ B.map (scale p j) := by
    intro x hx
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (g hx)
    refine Submodule.mem_sup.mpr ⟨a,ha,_,⟨b,⟨hb,?_⟩,rfl⟩,rfl⟩
    have hd := (depth p 1 M).sub_mem hx.2 (show a ∈ depth p 1 M from M.nsmul_mem ha _)
    rw [add_sub_cancel_left] at hd
    change p^(j+1) • b ∈ M
    rw [pow_succ',mul_smul]
    simpa only [pow_one] using (show p^1 • (p^j • b) ∈ M from hd)
  have hs : soc p R M ≤ relDrop p j R M := by
    have eq : B ⊓ M.comap (scale p j) = R ⊓ depth p j M := by
      exact (inf_assoc R _ _).trans
        (congrArg (R ⊓ ·) (inf_eq_right.mpr (depth_incr (p:=p) M (Nat.le_succ j))))
    have h' := rk_ker B M (scale p j)
    rw [rk,eq] at h'
    rw [soc,relDrop,cod,cod,cod,cod,←sub_div,←sub_div]
    apply div_mono_p
    change _ ≤ vol X - vol (R ⊓ depth p j M : Submodule ℤ X) - (vol X - vol B)
    linarith [mono h]
  have hd : relDrop p j R M ≤ cod p (R ⊓ depth p j M) - cod p R :=
    sub_le_sub_left (cod_anti inf_le_left) _
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg j),relDrop_mul (p:=p) hm j]

end
end TwinFiltration
