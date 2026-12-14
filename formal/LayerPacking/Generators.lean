import LayerPacking.Step

/-! Generators of a window of layers, not of the ambient group. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X]

lemma spanning (hp : p.Prime) {L B : Submodule ℤ X} (h : L ≤ B)
    (he : ∀ x ∈ B, p^1 • x ∈ L) :
    ∃ S : Finset X, ↑S ⊆ (B : Set X) ∧ B ≤ L ⊔ span ℤ (S:Set X) ∧
      (S.card:ℝ) ≤ cod p L - cod p B := by
  classical
  let F (S : Finset X) := L ⊔ span ℤ (S:Set X)
  let A := {S : Finset X | ↑S ⊆ (B : Set X) ∧ (S.card:ℝ) ≤ cod p L - cod p (F S)}
  have hA : A.Nonempty := ⟨∅,by simp [A,F]⟩
  obtain ⟨S,hS,hmax⟩ := Set.Finite.exists_maximalFor Finset.card A (Set.toFinite A) hA
  change ↑S ⊆ (B : Set X) ∧ (S.card:ℝ) ≤ cod p L - cod p (F S) at hS
  have hu : F S ≤ B := sup_le h (span_le.mpr hS.1)
  refine ⟨S,hS.1,?_,hS.2.trans (sub_le_sub_left (cod_anti hu) _)⟩
  intro x hx
  by_contra hn
  change x ∉ F S at hn
  have h₁ : L ≤ F S := le_sup_left
  have h₂ : F S ≤ F (insert x S) :=
    sup_le_sup_left (span_mono (by simp)) _
  have h₃ : x ∈ F (insert x S) := (show span ℤ ((insert x S : Finset X):Set X) ≤
    F (insert x S) from le_sup_right) (subset_span (by simp))
  have hd := step_gap hp h₂ h₃ hn (h₁ (he x hx))
  have hxs : x ∉ S := fun hm => hn
    ((show span ℤ (S:Set X) ≤ F S from le_sup_right) (subset_span hm))
  have ha : insert x S ∈ A := by
    constructor
    · simpa using (Set.insert_subset hx hS.1)
    · rw [Finset.card_insert_of_notMem hxs,Nat.cast_add,Nat.cast_one]
      linarith [hS.2]
  have := hmax ha (Finset.card_le_card (Finset.subset_insert x S))
  rw [Finset.card_insert_of_notMem hxs] at this
  omega

lemma generate_window (hp : p.Prime) (U : Submodule ℤ X) {m n : ℕ} (hm : m ≤ n) :
    ∃ S : Finset X, ↑S ⊆ (depth p n U : Set X) ∧
      depth p n U ≤ depth p m U ⊔ span ℤ (S:Set X) ∧
      ((m:ℝ)+1)*S.card ≤ cod p U := by
  let B := depth p n U
  let A := depth p m U
  let D := (p^1 • LinearMap.id : X →ₗ[ℤ] X)
  let L := A ⊔ B.map D
  have hab : A ≤ B := depth_incr U hm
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
  refine ⟨S,hS,?_,(mul_le_mul_of_nonneg_left hc' (by positivity)).trans (drop_budget U m)⟩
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
    (U.nsmul_mem (mem_depth.mp hy) _)
  exact (M.sub_mem_iff_left h').mp he

end
end LayerPacking
