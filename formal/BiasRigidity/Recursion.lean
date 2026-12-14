import BiasRigidity.Width
import BiasRigidity.Exact
import PrimitiveInverse.Inverse

/-! At the center, each input has bounded width. At any other
fixed bias, finitely many lower-weight models suffice and their
bounds can be maximized. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

open BiasSpectrum.Model
variable {κ A : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

variable (χ : AddChar A ℂ) (a : ℝ) (M : Model κ A N)

private abbrev Tests := {p : (s : Slot κ) × AddChar (M.H s).obj ℂ //
    2 ≤ p.1.val.card ∧ p.2 ≠ 0}

def Bound (B : ℕ) := ∀ (n : κ → ℕ) (F : M.Atoms n), M.tested F →
    bias χ (fun x => M.P (assemble F x)) = a →
    ∀ i, width (fun x => χ (M.P (assemble F x))) i ≤ B

theorem model_bound : ∃ B, Bound χ a M B := by
  induction M using WellFounded.induction
      (InvImage.wf (weight (κ:=κ) (A:=A) (N:=N)) Ordinal.lt_wf) with
  | h M ih =>
    by_cases he : bias χ M.P = a
    · let b := fun i : κ => Nat.card (M.H (oneSlot i)).obj
      refine ⟨Finset.univ.sup b,?_⟩
      intro n F hf ha i
      exact (width_center M.linear hf.1 χ (ha.trans he.symm) i).trans
        (Finset.le_sup (f:=b) (Finset.mem_univ i))
    let O := {μ : Law A | ‖μ χ‖ ≠ a}
    have ho : IsOpen O := isOpen_ne_fun (continuous_apply χ).norm continuous_const
    obtain ⟨ε,hε,haway⟩ := away_from_center M.P (ho.mem_nhds he)
    have hs := exact_step (M.local_of_field (PrimitiveInverse.inverse κ))
    have h : ∀ z : Tests M, ∃ B : ℕ,
        ∀ (n : κ → ℕ) (F : M.Atoms n), M.tested F →
          bias χ (fun x => M.P (assemble F x)) = a →
          ε ≤ bias z.val.2 (F z.val.1) →
          ∀ i, width (fun x => χ (M.P (assemble F x))) i ≤ B := by
      intro z
      obtain ⟨S,hS,hmem⟩ := hs z.val.1 z.property.1 z.val.2 z.property.2 ε hε
      choose b hb using fun L : S => ih L.val (hS L L.property).1
      refine ⟨Finset.univ.sup b,?_⟩
      intro n F hf ha hψ i
      obtain ⟨L,hL,G,hg,heq⟩ := hmem n F hf hψ
      have h₁ := hb ⟨L,hL⟩ n G hg (by rw [heq];exact ha) i
      have h₂ : (fun x => χ (L.P (assemble G x))) =
          (fun x => χ (M.P (assemble F x))) := funext fun x => congrArg χ (congrFun heq x)
      rw [h₂] at h₁
      exact h₁.trans (Finset.le_sup (f:=b) (Finset.mem_univ _))
    choose b hb using h
    refine ⟨Finset.univ.sup b,?_⟩
    intro n F hf ha i
    obtain ⟨s,ψ,hψ,hb'⟩ := haway hf.1 (fun h' => h' ha)
    have h₂ : 2 ≤ s.val.card := by
      have hpos := Finset.card_pos.mpr s.property
      by_contra! hl
      rw [hf.2 s (by omega) ψ hψ] at hb'
      exact hε.not_ge hb'
    let z : Tests M := ⟨⟨s,ψ⟩,h₂,hψ⟩
    exact (hb z n F hf ha hb' i).trans (Finset.le_sup (f:=b) (Finset.mem_univ _))

theorem free_bound (N : ℕ) [NeZero N] (hk : 2 ≤ Fintype.card κ) :
    ∃ B : ℕ, ∀ (n : κ → ℕ) (f : Free.Data N n → ZMod N), (∀ i, LinearAt (input i) f) →
      bias ZMod.stdAddChar f = a →
      ∀ i, width (fun x => ZMod.stdAddChar (f x)) i ≤ B := by
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let ann := ZModModule.char_nsmul_eq_zero N (G:=ZMod N)
  obtain ⟨B,hB⟩ := model_bound ZMod.stdAddChar a (Base.entry κ ann)
  refine ⟨B,?_⟩
  intro n f hf ha i
  have h := Base.all_tested ann hk (full_atom hf)
  have he : (fun x => (Base.entry κ ann).P (assemble (Base.allSlots ann f) x)) = f :=
    funext fun _ => if_pos rfl
  have hw := hB n _ h (by rw [he];exact ha) i
  simpa only [show ∀ x, (Base.entry κ ann).P (assemble (Base.allSlots ann f) x) = f x from
    fun x => congrFun he x] using hw

#print axioms model_bound
#print axioms free_bound

end
end BiasRigidity
