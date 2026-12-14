import LayerPacking.Depth

/-! Unit gaps can be witnessed locally, without choosing a decomposition. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

lemma unit_vol (hp : p.Prime) [Finite X] (x : X) (hx : x ≠ 0)
    {n : ℕ} (h : p^n • x = 0) : Real.log p ≤ vol X := by
  induction n generalizing x with
  | zero => simp [hx] at h
  | succ n ih =>
    by_cases he : p • x = 0
    · have h₁ : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
      have e : addOrderOf x = p := by
        rcases hp.eq_one_or_self_of_dvd _ h₁ with hn | hn
        · have : addOrderOf x • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
          simp [hn,hx] at this
        · exact hn
      have hc : p ≤ Nat.card X := by
        rw [←e, ←Nat.card_zmultiples x]
        exact Nat.card_le_card_of_injective _ (AddSubgroup.zmultiples x).subtype_injective
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hc)
    · rw [pow_succ,mul_smul] at h
      exact ih _ he h

variable [Finite X]

lemma step_gap (hp : p.Prime) {A B : Submodule ℤ X} (hab : A ≤ B)
    {x : X} (hx : x ∈ B) (hn : x ∉ A) {n : ℕ} (h : p^n • x ∈ A) :
    cod p B + 1 ≤ cod p A := by
  haveI : Finite (X ⧸ A) := Finite.of_surjective _ A.mkQ_surjective
  let y : B.map A.mkQ := ⟨A.mkQ x,x,hx,rfl⟩
  have hy : y ≠ 0 := fun he => hn ((Submodule.Quotient.mk_eq_zero A).mp
    (show A.mkQ x = 0 from congrArg Subtype.val he))
  have ht : p^n • y = 0 := by
    apply Subtype.ext
    change p^n • A.mkQ x = 0
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero A).mpr h
  have hs := unit_vol hp y hy ht
  have e := onto_quotient A B
  rw [sup_eq_right.mpr hab] at e
  rw [cod,cod,← le_sub_iff_add_le',← sub_div,le_div_iff₀ (lg_pos hp)]
  linarith

def Primary (p : ℕ) (X : Type*) [AddCommGroup X] := ∀ x : X, ∃ n : ℕ, p^n • x = 0

lemma top_depth_lt (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X)
    {n : ℕ} (h : cod p U < n+1) : depth p n U = ⊤ := by
  by_contra hn
  have ht : ∃ x : X, x ∉ depth p n U := by
    by_contra! h'; exact hn (top_unique fun x _ => h' x)
  obtain ⟨x,hx⟩ := ht
  obtain ⟨k,hk⟩ := hX x
  let L := depth p n U
  have hs : ∃ y : X, y ∉ L ∧ p • y ∈ L := by
    suffices ∀ k : ℕ, ∀ z : X, z ∉ L → p^k • z = 0 → ∃ y : X, y ∉ L ∧ p • y ∈ L from
      this k x hx hk
    intro i
    induction i with
    | zero =>
      intro z hz he
      simp only [pow_zero,one_smul] at he
      exact (hz (he.symm ▸ L.zero_mem)).elim
    | succ i ih =>
      intro z hz he
      by_cases h' : p • z ∈ L
      · exact ⟨z,hz,h'⟩
      rw [pow_succ,mul_smul] at he
      exact ih _ h' he
  obtain ⟨y,hy,ht⟩ := hs
  have h₁ : L ≤ depth p 1 L := fun _ hu => L.nsmul_mem hu _
  have ht' : p^1 • y ∈ L := by simpa using ht
  have h₂ := step_gap hp h₁ (mem_depth.mpr ht') hy ht'
  have h₃ : 1 ≤ dropP p L := by unfold dropP;linarith
  have h₄ : ((n:ℝ)+1) * dropP p L ≤ cod p U := drop_budget U n
  linarith [mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ n+1)]

lemma top_depth (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X)
    {n : ℕ} (h : cod p U ≤ n) : depth p n U = ⊤ :=
  top_depth_lt hp hX U (by linarith)

end
end LayerPacking
