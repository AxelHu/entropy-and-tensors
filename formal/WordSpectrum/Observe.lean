import WordSpectrum.Uniform

/-! All positive Fourier moments reflect the entire derivative filtration. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d m : ℕ} {c : Symbol (d+2)} {A : Type} [AddCommGroup A] [Fintype A]

variable {F : Law A → ℝ}

theorem observe_subset {S : Set (Law A)} (h : S ⊆ genuine (Fin (d+2)) A)
    (hs : StrictStatistic (A:=A) F) (a : Rank) :
    stage (closure (F '' S)) a = F '' stage (closure S) a := by
  have hb : closure S ⊆ laws (Fin (d+2)) A := closure_mono h
  have hc := (laws_compact (by simp)).of_isClosed_subset isClosed_closure hb
  have he : closure (F '' S) = F '' closure S :=
    Subset.antisymm (closure_minimal (image_mono subset_closure) (hc.image hs.1).isClosed)
      (image_closure_subset_closure_image hs.1)
  rw [he]
  refine stage_local_separation hc hs.1 ?_ a
  intro μ hμ
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have hd : 2 ≤ Fintype.card (Fin (d+2)) := by simp
  have hm := (laws_represent (PrimitiveInverse.inverse _) hd
    (fun x : A => (show Fintype.card A • x = 0 from card_nsmul_eq_zero)) μ (hb hμ)).2
  filter_upwards [hm] with ν hv
  intro hν e
  have t := hv (hb hν)
  have he := hs.2.2 μ ν t e.symm
  funext χ
  have h := PrimitiveInverse.inverse (Fin (d+2))
  exact (laws_real h hd (hb hν) χ).trans
    ((congrArg Complex.ofReal (le_antisymm (he χ) (t χ))).trans
      (laws_real h hd (hb hμ) χ).symm)

theorem observe (c : Symbol (d+2)) (hs : StrictStatistic (A:=A) F) (a : Rank) :
    stage (closure (F '' generated c A)) a = F '' stage (output c A) a :=
  observe_subset (generated_sub c) hs a

theorem final_moment (hc : Primitive c) (hm : 0 < m) :
    stage (closure (moment m '' generated c A)) (ω^(d:Rank)*(primeLength (Nat.card A) : Rank)) =
      {(Fintype.card A:ℝ)⁻¹} := by
  rw [observe c (moment_strict hm),final_law hc,image_singleton,moment_independent hm]

end WordSpectrum
