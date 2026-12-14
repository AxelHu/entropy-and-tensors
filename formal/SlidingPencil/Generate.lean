import LayerPacking.Generators
import LayerPacking.PairRank
import LayerPacking.Torsion

/-! Cost of generating just the needed part of the image of a restricted pairing. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X]

lemma generate_bound (hp : p.Prime) (hX : Primary p X) (A : Submodule ℤ X) :
    ∃ S : Finset X, (⊤ : Submodule ℤ X) ≤ A ⊔ span ℤ (S:Set X) ∧
      (S.card:ℝ) ≤ dropP p A := by
  obtain ⟨n,h⟩ := exists_nat_ge (cod p A)
  let B := depth p n A
  have e : B = ⊤ := top_depth hp hX A h
  let D := (p^1 • LinearMap.id : X →ₗ[ℤ] X)
  let L := A ⊔ B.map D
  have hab : A ≤ B := e.symm ▸ le_top
  have hl : L ≤ B := by
    refine sup_le hab ?_
    rintro _ ⟨x,hx,rfl⟩
    exact B.nsmul_mem hx _
  have he : ∀ x ∈ B, p^1 • x ∈ L := fun x hx =>
    (show B.map D ≤ L from le_sup_right) ⟨x,hx,rfl⟩
  obtain ⟨S,hS,hB,hc⟩ := spanning hp hl he
  have hc' : (S.card : ℝ) ≤ dropP p A := by
    have hr := rk_ker B A D
    rw [rk] at hr
    have hj : vol (B ⊓ A.comap D : Submodule ℤ X) ≤ vol (depth p 1 A) := mono inf_le_right
    apply hc.trans
    rw [dropP,cod,cod,cod,cod,← sub_div,← sub_div]
    apply div_mono_p
    unfold L;linarith

  refine ⟨S,?_,hc'⟩
  rw [←e]
  let M := A ⊔ span ℤ (S:Set X)
  have aux : ∀ j : ℕ, ∀ x ∈ B, ∃ y ∈ B, x - p^j • y ∈ M := by
    intro j
    induction j with
    | zero => exact fun x hx => ⟨x,hx,by simp⟩
    | succ j ih =>
      intro x hx
      obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (hB hx)
      obtain ⟨z,hz,c,⟨y,hy,ey⟩,ec⟩ := Submodule.mem_sup.mp ha
      have ex : x = (z+b) + p • y := by
        have hc : c = p • y := by simpa [D] using ey.symm
        rw [← e, ← ec,hc,add_right_comm]
      have hz' : z+b ∈ M := Submodule.mem_sup.mpr ⟨z,hz,b,hb,rfl⟩
      obtain ⟨w,hw,hh⟩ := ih _ hy
      refine ⟨w,hw,?_⟩
      rw [ex,pow_succ',mul_smul,add_sub_assoc,← smul_sub]
      exact M.add_mem hz' (M.nsmul_mem hh _)
  intro x hx
  obtain ⟨y,hy,he⟩ := aux n x hx
  have h' : p^n • y ∈ M := (show A ≤ M from le_sup_left)
    (mem_depth.mp hy)
  exact (M.sub_mem_iff_left h').mp he

abbrev block (D : Pair X Y W) (F : Submodule ℤ X) (G : Submodule ℤ Y) : Pair F G W :=
  (D.domRestrict F).compl₂ G.subtype

omit [Finite X] in
lemma block_smul (D : Pair X Y W) (F : Submodule ℤ X) (G : Submodule ℤ Y) (n : ℕ) :
    block (n • D) F G = n • block D F G := by ext; rfl

omit [Finite X] in
lemma cod_inside (F U : Submodule ℤ X) :
    cod p (U.comap F.subtype) = cod p (F ⊓ U) - cod p F := by
  rw [cod,cod,cod,← sub_div,vol_congr (Submodule.equivMapOfInjective F.subtype
    F.subtype_injective _).toEquiv,Submodule.map_comap_subtype]
  congr 1;ring

omit [Finite X] in
lemma in_block (hX : Primary p X) (F : Submodule ℤ X) : Primary p F := by
  intro x
  obtain ⟨k,hk⟩ := hX x; exact ⟨k,Subtype.ext hk⟩

end
end SlidingPencil
