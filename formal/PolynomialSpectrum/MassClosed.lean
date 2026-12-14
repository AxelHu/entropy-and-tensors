import PolynomialSpectrum.Closed
import PolynomialSpectrum.Lower

/-! All probability limits are attained, even for growing systems of equations. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {N d : ℕ} [NeZero N] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  [Fintype X] [Fintype Y]

lemma read_linear {F : X × Y → ZMod N} (hf : Split (d+1) F) (hz : ∀ x, F (x,0) = 0) :
    projection (law F) ∈ actualMass d := by
  let Q (x : X) (y : Y) := F (x,y)
  have hq : Poly d Q := by
    apply poly_pi.mpr
    intro y
    let π : X →+ X × Y := (AddMonoidHom.id X).prod 0
    convert (poly_succ.mp hf.poly (0,y)).pull π using 1
    funext x
    change F (x,y) = F (x+0,0+y) - F (x,0)
    rw [add_zero,zero_add,hz,sub_zero]
  refine ⟨{obj:=X},{obj:=Y → ZMod N},Q,hq,?_⟩
  have he (x : X) : (𝔼 y, ZMod.stdAddChar (F (x,y))) =
      if Q x = 0 then (1:ℂ) else 0 := by
    let φ : Y →+ ZMod N := packHom (Q x) (fun y z => by
      simpa [Q,slope,hz] using hf.linear_slope x y z)
    let ψ := ZMod.stdAddChar.compAddMonoidHom φ
    have ez : ψ = 0 ↔ Q x = 0 := by
      constructor
      · intro h
        funext y
        apply ZMod.injective_stdAddChar
        rw [Pi.zero_apply,AddChar.map_zero_eq_one]
        exact DFunLike.congr_fun h y
      · intro h
        ext y
        change ZMod.stdAddChar (Q x y) = 1
        rw [h,Pi.zero_apply,AddChar.map_zero_eq_one]
    change (𝔼 y, ψ y) = _
    rw [AddChar.expect_eq_ite]
    simp only [ez]
  rw [projection,law,mean,prod_mean]
  simp only [he]
  simp [mass,Fintype.expect_eq_sum_div_card]
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : Q x = 0 <;> simp [h]

theorem exact_window (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N),
      Ioi ε ∩ zeros d ⊆ projection '' mixed (d+1) (ZMod N) := by
  let N := orderBound d ε
  haveI : NeZero N := ⟨(orderBound_pos d ε).ne'⟩
  refine ⟨N,inferInstance,isOpen_Ioi.inter_closure.trans
    (closure_minimal ?_ ((mixed_compact _ _).image (projection_cont N)).isClosed)⟩
  rintro _ ⟨h,⟨X,A,P,hp,rfl⟩⟩
  obtain ⟨F,hf,hz,hc⟩ := make_joint (N:=N) hp (exponent hp he (le_of_lt h))
  exact ⟨law F,⟨X,{obj:=AddChar A.obj ℂ},F,hf,hz,rfl⟩,by simp [projection,hc]⟩

theorem mass_attained (d : ℕ) : zeros d = actualMass d := by
  refine Subset.antisymm ?_ subset_closure
  intro r hr
  rcases (zeros_nonneg hr).eq_or_lt with he|he
  · subst r
    refine ⟨{obj:=ZMod 2},{obj:=ZMod 2},fun _ => 1,poly_const _ _,?_⟩
    change mass (fun _ : ZMod 2 => (1:ZMod 2)) = 0
    simp [mass]
  obtain ⟨N,t,hN⟩ := exact_window d (half_pos he)
  obtain ⟨_,⟨X,Y,F,hf,hz,rfl⟩,rfl⟩ := hN ⟨half_lt_self he,hr⟩
  exact read_linear hf hz

theorem system_spectrum (d : ℕ) :
    IsClosed (actualMass (d+1)) ∧ (∀ r ∈ actualMass (d+1), ∃ q : ℚ, (q:ℝ) = r) ∧
    stage (actualMass (d+1)) (ω^(d:Rank)) = {0} := by
  rw [←mass_attained]
  exact ⟨isClosed_closure,fun _ hr => zeros_rational hr,zeros_last d⟩

#print axioms mass_attained
#print axioms system_spectrum

end PolynomialSpectrum
