import BiasCompression.Wong

/-! Independence modulo the stable cut. Working in the submodule
lattice avoids any assumption about splitting submodules. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable {I : Type*} (s : I → R)
  (U : Submodule R M) (H : Submodule R N) (D A : M →ₗ[R] N)

def eig (i : I) := cut U H (A + s i • D)
def spanAt (J : Finset I) := cut U H D ⊔ J.sup (eig s U H D A)

lemma capAt (J : Finset I) : spanAt s U H D A J ≤ U :=
  sup_le inf_le_left (Finset.sup_le fun _ _ => inf_le_left)

lemma project {P : Submodule R M} (hp : P ≤ U) (hc : cut U H D ≤ P)
    {x : M} (hx : x ∈ U) (hm : D x ∈ grow P H D) : x ∈ P := by
  obtain ⟨h,hh,_,⟨z,hz,rfl⟩,e⟩ := Submodule.mem_sup.mp hm
  have hsub : x-z ∈ cut U H D := by
    refine ⟨U.sub_mem hx (hp hz),?_⟩
    change D (x-z) ∈ H
    rw [map_sub, ← e,add_sub_cancel_right]
    exact hh
  simpa using P.add_mem (hc hsub) hz

lemma translate {P : Submodule R M} (a b : R) {x : M}
    (hx : x ∈ P) (ha : (A + a • D) x ∈ H) : (A + b • D) x ∈ grow P H D := by
  have n : D x ∈ grow P H D :=
    (show P.map D ≤ grow P H D from le_sup_right) ⟨x,hx,rfl⟩
  have n' : (A+a • D) x ∈ grow P H D :=
    (show H ≤ grow P H D from le_sup_left) ha
  have e : (A + b • D) x = (A + a • D) x + (b-a) • D x := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply,sub_smul]; abel
  rw [e]; exact (grow P H D).add_mem n' ((grow P H D).smul_mem _ n)

lemma translate_span (st : (cut U H D).map A ≤ H) (J : Finset I) (k : I) :
    spanAt s U H D A J ≤ (grow (spanAt s U H D A J) H D).comap (A+s k • D) := by
  apply sup_le
  · intro x hx
    apply translate H D A (s k) (s k) ((show cut U H D ≤ spanAt s U H D A J from le_sup_left) hx)
    exact (stable_cut U D A st (s k) hx).2
  · apply Finset.sup_le
    intro i hi x hx
    exact translate H D A (s i) (s k)
      (show x ∈ spanAt s U H D A J from (show eig s U H D A i ≤ spanAt s U H D A J from le_trans (Finset.le_sup hi) le_sup_right) hx) hx.2

theorem independent (st : (cut U H D).map A ≤ H)
    (sep : ∀ i j, i ≠ j → IsUnit (s i - s j)) (J : Finset I) (i : I) (hi : i ∉ J) :
    eig s U H D A i ⊓ spanAt s U H D A J = cut U H D := by
  classical
  refine le_antisymm ?_ (le_inf (stable_cut U D A st (s i)) le_sup_left)
  intro x hx
  obtain ⟨hxi,hxJ⟩ := hx
  induction J using Finset.induction_on with
  | empty => simpa [spanAt] using hxJ
  | @insert k J hk ih =>
    have hik : k ≠ i := by rintro rfl; exact hi (mem_insert_self _ _)
    apply ih (fun m => hi (mem_insert_of_mem m))
    apply ((spanAt s U H D A J).smul_mem_iff_of_isUnit (sep _ _ hik)).mp
    apply project U H D (capAt s U H D A J) le_sup_left (U.smul_mem _ hxi.1)
    rw [show D ((s k-s i) • x) = (A+s k • D) x - (A+s i • D) x by
      rw [map_smul]; simp only [sub_smul,LinearMap.add_apply,LinearMap.smul_apply]; abel]
    apply Submodule.sub_mem
    · rw [spanAt,Finset.sup_insert,sup_left_comm] at hxJ
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hxJ
      rw [map_add]
      apply Submodule.add_mem
      · exact (show H ≤ grow (spanAt s U H D A J) H D from le_sup_left) hy.2
      · exact translate_span s U H D A st J k hz
    · exact (show H ≤ grow (spanAt s U H D A J) H D from le_sup_left) hxi.2

end
end BiasCompression
