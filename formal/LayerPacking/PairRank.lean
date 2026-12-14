import LayerPacking.Step

/-! Restricted ranks of cyclic-valued pairings. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

abbrev Pair (X Y W : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W] :=
  X →ₗ[ℤ] Y →ₗ[ℤ] W

def vanish (W : Type*) [AddCommGroup W] (V : Submodule ℤ Y) :
    Submodule ℤ (Y →ₗ[ℤ] W) where
  carrier := { f | ∀ y ∈ V, f y = 0 }
  add_mem' := by intro f g hf hg y hy; simp [hf y hy,hg y hy]
  zero_mem' := by simp
  smul_mem' := by intro c f hf y hy; simp [hf y hy]

def weight (p : ℕ) (U : Submodule ℤ X) (V : Submodule ℤ Y) (D : Pair X Y W) :=
  rk U (vanish W V) D / Real.log p

variable [Finite X] [Finite Y] [Finite W]

omit [Finite X] in
lemma weight_nonneg (U : Submodule ℤ X) (V : Submodule ℤ Y) (D : Pair X Y W) :
    0 ≤ weight p U V D := by
  haveI := hom_finite Y W
  simpa only [weight,zero_div] using div_mono_p (p:=p) (rk_nonneg U (vanish W V) D)

lemma weight_lt_one (hp : p.Prime) (hX : Primary p X)
    {U : Submodule ℤ X} {V : Submodule ℤ Y} {D : Pair X Y W}
    (h : weight p U V D < 1) : ∀ x ∈ U, ∀ y ∈ V, D x y = 0 := by
  intro x hx y hy
  by_contra he
  let K := U ⊓ (vanish W V).comap D
  have hk : x ∉ K := fun hh => he ((show ∀ y ∈ V, D x y = 0 from hh.2) y hy)
  obtain ⟨n,hn⟩ := hX x
  have h₁ := step_gap hp (inf_le_left : K ≤ U) hx hk (n:=n) (by rw [hn]; exact K.zero_mem)
  haveI := hom_finite Y W
  have h₂ : weight p U V D = cod p K - cod p U := by
    rw [weight,rk_ker,cod,cod,← sub_div]
    unfold K
    congr 1; ring
  linarith

lemma weight_le_ker (U : Submodule ℤ X) (V : Submodule ℤ Y) (D : Pair X Y W) :
    weight p U V D ≤ cod p (LinearMap.ker D) := by
  haveI := hom_finite Y W
  rw [weight,rk_ker,cod]
  apply div_mono_p
  have h : (U ⊓ D.ker) ≤ U ⊓ (vanish W V).comap D := by
    rintro x ⟨hu,hx⟩
    exact ⟨hu,show D x ∈ vanish W V from
      (show D x = 0 from hx).symm ▸ (vanish W V).zero_mem⟩
  have h₁ : vol (U ⊔ D.ker : Submodule ℤ X) ≤ vol X := by
    simpa only [vol_top] using mono (le_top (a:=U ⊔ D.ker))
  linarith [mono h,modulus U D.ker]

omit [Finite X] [Finite Y] [Finite W] in
lemma ker_smul (D : Pair X Y W) (m : ℕ) :
    LinearMap.ker (p^m • D) = depth p m D.ker := by
  ext x;rw [mem_depth,LinearMap.mem_ker,LinearMap.mem_ker,map_nsmul];rfl

variable [IsAddCyclic W]
omit [Finite Y] in
lemma flip_bound (D : Pair X Y W) :
    vol X - vol D.ker ≤ vol D.flip.range := by
  have h : (ev D.flip.range).ker ≤ D.ker := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext y
    exact LinearMap.congr_fun (show ev D.flip.range x = 0 from hx) ⟨_,y,rfl⟩
  haveI := hom_finite X W
  linarith [mono h,ev_bound D.flip.range]

lemma box_rank (U : Submodule ℤ X) (V : Submodule ℤ Y) (D : Pair X Y W)
    (h : ∀ x ∈ U, ∀ y ∈ V, D x y = 0) :
    cod p D.ker ≤ cod p U + cod p V := by
  let A := D.domRestrict U
  have h₁ : V ≤ A.flip.ker := by
    intro y hy
    rw [LinearMap.mem_ker]; ext x
    exact h _ x.property _ hy
  have h₂ := flip_bound A
  have h₃ := split A.flip
  rw [cod,cod,cod,← add_div]
  apply div_mono_p
  have h₄ : vol A.ker ≤ vol D.ker :=
    Real.log_le_log (pos _) (by
      exact_mod_cast Nat.card_le_card_of_injective
        (fun x : A.ker => (⟨x.1.1,x.property⟩ : D.ker))
        (by intro x y he; exact Subtype.ext (Subtype.ext (congrArg (fun z : D.ker => z.1) he))))
  linarith [mono h₁]

end
end LayerPacking
