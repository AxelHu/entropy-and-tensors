import PolynomialSpectrum.Cloud

/-! Affine laws form a finite set over each fixed target. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {X A : Type} [AddCommGroup X] [Fintype X] [AddCommGroup A] [Fintype A]

omit [Fintype X] [Fintype A] in
lemma affine_of_poly {P : X → A} (hp : Poly 1 P) :
    ∃ φ : X →+ A, ∀ x, P x = φ x + P 0 := by
  let f (x : X) := P x - P 0
  have h (x y : X) : f (x+y) = f x + f y := by
    have hh := poly_succ.mp hp y
    rw [Poly] at hh
    have he := hh x 0
    simp only [diff,zero_add] at he
    unfold f
    rw [←he]
    abel
  exact ⟨packHom f h,fun x => (sub_add_cancel _ _).symm⟩

omit [Fintype A] in
lemma affine_entry {P : X → A} (hp : Poly 1 P) (χ : AddChar A ℂ) :
    law P χ ∈ insert (0:ℂ) (range χ) := by
  obtain ⟨φ,h⟩ := affine_of_poly hp
  have e : law P χ = (𝔼 x, χ.compAddMonoidHom φ x) * χ (P 0) := by
    rw [law,mean,Finset.expect_mul]
    apply Finset.expect_congr rfl
    intro x _
    rw [h x,χ.map_add_eq_mul]
    rfl
  rw [e,AddChar.expect_eq_ite]
  split
  · rw [one_mul];exact mem_insert_of_mem _ (mem_range_self _)
  · rw [zero_mul];exact mem_insert _ _

lemma affine_finite (A : Type) [AddCommGroup A] [Fintype A] :
    (exactLaws 1 A).Finite := by
  have h : {μ : Law A | ∀ χ : AddChar A ℂ, μ χ ∈ insert (0:ℂ) (range χ)}.Finite :=
    Set.Finite.pi' (t:=fun χ : AddChar A ℂ => insert (0:ℂ) (range χ))
      (fun χ => (finite_range χ).insert 0)
  refine h.subset ?_
  rintro _ ⟨X,P,hp,rfl⟩ χ
  exact affine_entry hp χ

lemma cloud_one (A : Type) [AddCommGroup A] [Fintype A] :
    cloud 1 A = exactLaws 1 A := (affine_finite A).isClosed.closure_eq

lemma finite_derivative {T : Type*} [TopologicalSpace T] [T1Space T] {S : Set T}
    (h : S.Finite) : stage S 1 = ∅ := by
  apply subset_empty_iff.mp
  intro x hx
  have ha := (mem_stage.mp hx).2 0 zero_lt_one
  rw [stage_zero] at ha
  obtain ⟨y,⟨hy,hs⟩,hn⟩ := accPt_iff_nhds.mp ha _
    ((h.diff (t:={x})).isClosed.isOpen_compl.mem_nhds (by simp))
  exact hy ⟨hs,hn⟩

end PolynomialSpectrum
