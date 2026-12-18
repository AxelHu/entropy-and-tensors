import PlaneDiameter.UpperMarks
import PlaneDiameter.UpperRowProof

/-! The exact upper bound and the geometric subdivision both follow
for the actual grid when the integer checker accepts its weights. -/

namespace PlaneDiameter.UpperAssembly

open UpperCoordinates UpperGridData UpperGridAngles UpperRowCheck UpperRowProof UpperMarks

theorem certified_grid (n m : ℕ) (k : Fin 3 → ℕ) (z : Array ℤ)
    (hn : n ≤ 28) (hm : 0 < m) (hk : ∀ j, k j ≤ m)
    (h : upperCheck n (gridCoords n m k) z = true) :
    UpperTest (gridSet n m k) (budget - stamp n/500) := by
  have hcopy := h
  simp only [upperCheck,upperCheckGivenRows,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hcopy
  have hs : (gridCoords n m k).size = z.size := hcopy.1.1.1
  let L := upperLabels n m k
  have hsize : L.length = z.size := by simpa [L,gridCoords] using hs
  let label : Fin z.size → Label := fun i => L[i.val]'(by rw [hsize]; exact i.isLt)
  let y : Fin z.size → ℂ := exactCoord n m k ∘ label
  have hmem (i : Fin z.size) : label i ∈ upperLabels n m k := by
    change L[i.val]'(by rw [hsize]; exact i.isLt) ∈ L
    exact List.getElem_mem (by rw [hsize]; exact i.isLt)
  have hlabel (i : Fin z.size) : (gridCoords n m k)[i.val]! = coord n m k (label i) := by
    rw [getElem!_pos _ _ (by rw [hs]; exact i.isLt)]
    simp [gridCoords,label,L]
  have hy (i : Fin z.size) : ‖y i - scaled (gridCoords n m k)[i.val]!‖ ≤ 3/(outputScale:ℝ) := by
    rw [hlabel]
    exact rounded_coord n m k (label i) hn hm hk (hmem i)
  have hset : Set.range y = gridSet n m k := by
    ext v; constructor
    · rintro ⟨i,rfl⟩
      exact ⟨label i,hmem i,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (show u ∈ L from hu)
      refine ⟨⟨i,by rw [← hsize]; exact hi⟩,?_⟩
      exact congrArg (exactCoord n m k) he
  rw [← hset]
  exact upper_sound n _ z y h hy

theorem certified_panel_grid (n m : ℕ) (k : Fin 3 → ℕ) (z : Array ℤ)
    (hn : 0 < n) (hn₂ : n ≤ 28) (hm : 0 < m) (hK : ∀ j, k j ≤ m) (hk : Triangle (param m k))
    (h : upperCheck n (gridCoords n m k) z = true) :
    Panels (gridSet n m k) (n/500) (param m k) (stamp n) ∧
      UpperTest (gridSet n m k) (budget - stamp n/500) :=
  ⟨grid_panels n m k hn hn₂ hm hK hk, certified_grid n m k z hn₂ hm hK h⟩

end PlaneDiameter.UpperAssembly
