import LayerTree.Route
import LayerTree.Tally

/-! Inspect a single slot at specified exponents. Duplicates are
permitted in this upper bound; actual cuts need not be duplicated. -/
namespace LayerTree
open LayerPacking Submodule BiasCompression SlidingPencil
noncomputable section
variable {p n d e a b : ℕ} {X : Type*} [AddCommGroup X] [Finite X]

lemma inspect (hp : p.Prime) (U : Submodule ℤ X) (d : ℕ) :
    ∃ K ≤ U, depth p d K ≤ release p d U ∧
      cod p K - cod p U ≤ (d:ℝ)*dropP p U := by
  have h : release p d U ≤ depth p d U :=
    sup_le (fun _ hx => U.nsmul_mem hx _) (depth_mono bot_le _)
  exact TwinFiltration.launch hp (le_refl U) le_sup_left h le_sup_right

lemma inspections (hp : p.Prime) (U : Submodule ℤ X) (D : List ℕ) :
    ∃ K ≤ U, (∀ d ∈ D, depth p d K ≤ release p d U) ∧
      cod p K - cod p U ≤ (D.sum:ℝ)*dropP p U := by
  induction D with
  | nil => exact ⟨U,le_rfl,by simp,by simp⟩
  | cons d D ih =>
    obtain ⟨K,ku,h,c⟩ := ih
    obtain ⟨J,ju,f,b⟩ := inspect hp U d
    refine ⟨K ⊓ J,inf_le_left.trans ku,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact (depth_mono inf_le_right k).trans f
      exact (depth_mono inf_le_left k).trans (h k hk)
    rw [List.sum_cons,Nat.cast_add];linarith [cod_mod (p:=p) ku ju]

lemma cyclic_rank (hp : p.Prime) (U : Submodule ℤ X) [IsAddCyclic (X ⧸ U)] :
    dropP p U ≤ 1 := by
  letI : Finite (X ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  have h := cyclic_cut hp (depth p 1 U) U.mkQ (n:=1) (fun x hx => by
    rw [←map_nsmul];exact (Submodule.Quotient.mk_eq_zero U).mpr hx)
  have k : U ≤ depth p 1 U := fun _ hx => U.nsmul_mem hx _
  have hh : cod p U ≤ cod p (depth p 1 U)+ (1:ℝ) := by
    conv_lhs => rw [←inf_eq_right.mpr k]
    exact (show cod p (depth p 1 U ⊓ U) ≤ cod p (depth p 1 U)+1 from by
      have he : depth p 1 U ⊓ U.mkQ.ker = depth p 1 U ⊓ U := by rw [Submodule.ker_mkQ U]
      exact he ▸ (by simpa only [Nat.cast_one] using h :
        cod p (depth p 1 U ⊓ U.mkQ.ker) ≤ cod p (depth p 1 U)+1))
  rw [dropP];linarith

lemma profile (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) (d : ℕ) :
    ∃ L : Finset ℕ, Peaks p (release p d U) L ∧ (L.card:ℝ) ≤ dropP p U ∧
      (∑ l ∈ L, (l:ℝ)) ≤ cod p U ∧ (∀ l ∈ L, 0 < l ∧ (l:ℝ) ≤ cod p U) := by
  obtain ⟨L,h,a,b,c⟩ := spectrum hp hX (release p d U)
  have h₀ : U ≤ release p d U := le_sup_left
  exact ⟨L,h,a.trans (drop_anti h₀),b.trans (cod_anti h₀),
    fun l hl => ⟨(c _ hl).1,(c _ hl).2.trans (cod_anti h₀)⟩⟩

lemma slim_profile (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X)
    (hU : dropP p U ≤ 1) :
    ∃ a : ℕ → ℕ, ∀ d, Peaks p (release p d U) {a d} ∧ (a d:ℝ) ≤ cod p U := by
  choose L h c _b l using profile hp hX U
  have h₁ (d : ℕ) : ∃ a : ℕ, Peaks p (release p d U) {a} ∧ (a:ℝ) ≤ cod p U := by
    have k : (L d).card ≤ 1 := by exact_mod_cast (c d).trans hU
    by_cases z : (L d).Nonempty
    · obtain ⟨a,ha⟩ := z
      have g : L d = {a} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ha,fun b hb => Finset.card_le_one.mp k b hb a ha⟩
      exact ⟨a,g ▸ h d,(l d _ ha).2⟩
    exact ⟨0,fun i hi => False.elim (z ⟨_,h d i hi⟩),by simpa using cod_nonneg (p:=p) U⟩
  exact Classical.axiomOfChoice h₁

lemma cyclic_profile (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X)
    [IsAddCyclic (X ⧸ U)] :
    ∃ a : ℕ → ℕ, ∀ d, Peaks p (release p d U) {a d} ∧ (a d:ℝ) ≤ cod p U :=
  slim_profile hp hX U (cyclic_rank hp U)

end
end LayerTree
