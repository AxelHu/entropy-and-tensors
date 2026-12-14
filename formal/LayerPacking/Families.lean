import LayerPacking.Boxes

/-! A short input may be arbitrary; the other two cuts are uniform in it. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
variable {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

theorem family_cover (hp : p.Prime) (hX : Primary p X) {F : Tri Z X Y W}
    (hz : BoxZero F L U V) {b : ℝ} (c : cod p U + cod p V ≤ b)
    {m i : ℕ} (J : Finset ℕ) (hm : ∀ t ∈ J, 2*m ≤ t) (hi : J.card*b < (2:ℝ)^i) :
    ∃ (K : Submodule ℤ X) (M : Submodule ℤ Y),
      cod p K + cod p M ≤ i*(4*b) ∧ ∀ t ∈ J,
      ∀ x ∈ depth p t K, ∀ y ∈ depth p t M, ∀ z ∈ depth p m L, p^t • F z x y = 0 := by
  have h : ∀ z : depth p m L, cod p (depth p m (F z).ker) ≤ b ∧
      cod p (depth p m (F z).flip.ker) ≤ b := by
    intro z
    have ht : ∀ x ∈ U, ∀ y ∈ V, (p^m • F z) x y = 0 := by
      intro x hx y hy
      have := hz _ (mem_depth.mp z.property) x hx y hy
      rw [map_nsmul] at this; exact this
    rw [← ker_smul,← ker_smul]
    exact ⟨(box_rank U V _ ht).trans c, (box_rank V U (p^m • (F z).flip)
      (fun y hy x hx => ht x hx y hy)).trans (by rwa [add_comm])⟩
  obtain ⟨K,M,c',e⟩ := simultaneous hp hX J hm (F.domRestrict (depth p m L)) h hi
  exact ⟨K,M,c',fun t ht x hx y hy z h₀ => e _ ht _ hx _ hy ⟨z,h₀⟩⟩

theorem pair_family (hp : p.Prime) (hX : Primary p X) {F : Tri Z X Y W}
    (hz : BoxZero F ⊤ U V) {b i : ℕ} (c : cod p U + cod p V ≤ b)
    (hi : (b:ℝ)*b < (2:ℝ)^i) :
    ∃ (K : Submodule ℤ X) (M : Submodule ℤ Y),
      cod p K + cod p M ≤ i*(4*(b:ℝ)) ∧ ∀ t : ℕ,
      ∀ x ∈ depth p t K, ∀ y ∈ depth p t M, ∀ z, p^t • F z x y = 0 := by
  obtain ⟨K,M,h,e⟩ := family_cover hp hX hz c (m:=0) (i:=i) (Finset.range b)
    (by intros;simp) (by simpa using hi)
  refine ⟨K,M,h,fun t x hx y hy z => ?_⟩
  by_cases ht : t < b
  · exact e _ (Finset.mem_range.mpr ht) _ hx _ hy z (by simp)
  have hh := top_depth hp hX (F z).ker (n:=t)
    ((box_rank U V (F z) (hz z Submodule.mem_top)).trans
    (c.trans (by exact_mod_cast le_of_not_gt ht)))
  have hu : x ∈ depth p t (F z).ker := by rw [hh];exact Submodule.mem_top
  have hv := LinearMap.congr_fun (show F z (p^t • x) = 0 from mem_depth.mp hu) y
  simpa using hv

#print axioms pair_family

end
end LayerPacking
