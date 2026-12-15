import BilinearExplosion.Spoke

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion
variable {F : Submodule K (Bi K V)} {x : V} {N U : Submodule K V}

def silent (F : Submodule K (Bi K V)) (N : Submodule K V) :=
  ∀ B ∈ F, ∀ x ∈ N, ∀ y ∈ N, B x y = 0

lemma enlarged (ha : ∀ B ∈ F, ZeroDiag B) (hn : silent F N) (x : V) :
    silent (F ⊓ LinearMap.ker (test x)) (N ⊔ K ∙ x) := by
  intro B hB u hu v hv
  obtain ⟨a,ha',p,hp,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨b,hb',q,hq,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hp
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hq
  have hx : B x = 0 := hB.2
  have he : B a x = 0 := by rw [skew (ha B hB.1),hx];simp
  simp [map_add,map_smul,hx,he,hn B hB.1 a ha' b hb']

variable [FiniteDimensional K V]

lemma first_row (hx : x ∈ U) (hu : silent F U) :
    finrank K (F.map (test x)) + finrank K U ≤ finrank K V := by
  have hh : F.map (test x) ≤ U.dualAnnihilator := by
    rintro _ ⟨B,hB,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact hu B hB x hx
  have h := Submodule.finrank_mono hh
  have g := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  omega

/-- In a space spanned by null sites of codimension at most z,
the equations left over after finding a forced null subspace of
codimension b cost at most b z scalar entries. -/
theorem row_cost (U : ι → Submodule K V) (z : ℕ)
    (hfull : (⨆ i, U i) = ⊤) (hu : ∀ i, finrank K V ≤ finrank K (U i) + z)
    (ha : ∀ B ∈ F, ZeroDiag B) (hs : ∀ i, silent F (U i)) (hn : silent F N)
    (hb : finrank K V ≤ finrank K N + b) : finrank K F ≤ b * z := by
  induction b generalizing N F with
  | zero =>
    have he : N = ⊤ := Submodule.eq_of_le_of_finrank_eq le_top (by
      rw [finrank_top];have := N.finrank_le;omega)
    have hz : F = ⊥ := by
      apply bot_unique
      intro B hB
      change B = 0
      ext x y
      rw [he] at hn
      exact hn B hB x trivial y trivial
    rw [hz];simp
  | succ b ih =>
    by_cases h : finrank K V ≤ finrank K N + b
    · exact (ih ha hs hn h).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have ex : ∃ i, ∃ x ∈ U i, x ∉ N := by
      by_contra! he
      have H : (⨆ i, U i) ≤ N := iSup_le fun i x hx => he i x hx
      rw [hfull] at H
      have hh := Submodule.finrank_mono H
      rw [finrank_top] at hh
      omega
    obtain ⟨i,x,hx,hx'⟩ := ex
    have hl : N < N ⊔ K ∙ x := lt_of_le_not_ge le_sup_left (fun h =>
      hx' ((Submodule.span_singleton_le_iff_mem _ _).mp (le_sup_right.trans h)))
    have ht := Submodule.finrank_lt_finrank_of_lt hl
    have hr := ih (F:=F ⊓ LinearMap.ker (test x))
      (fun B hB => ha B hB.1) (fun i B hB => hs i B hB.1)
      (enlarged ha hn x) (by omega)
    have hi := first_row hx (hs i)
    have he := FactorialThreshold.image_cost (K:=K) (V:=Bi K V) (W:=Dual K V) (test x) F
    have hf := hu i
    rw [Nat.succ_mul]
    omega

end BilinearTails
end
