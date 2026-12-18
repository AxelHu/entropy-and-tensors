import PlaneDiameter.UpperAssembly

/-! Enumerate exactly the 292 sorted mesh cases in the upper comparison.
Neither the case count nor the membership specification relies on the
external proposal generator. -/

namespace PlaneDiameter.UpperCases

open UpperGridData UpperGridAngles UpperRowCheck UpperAssembly

structure Case where
  n : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

def checkedCases : List Case :=
  (List.range 28).flatMap fun t =>
    let n := t+1
    let m := gridWidth n
    (List.range (m+1)).flatMap fun a =>
      (List.range (a+1)).filterMap fun b =>
        let c := m-a-b
        if a+b ≤ m ∧ c ≤ b then some ⟨n,a,b,c⟩ else none

theorem num_cases : checkedCases.length = 292 := by decide +kernel

theorem case_mem (n a b c : ℕ) (hn : 1≤n) (hn₂ : n≤28) (hab : b≤a) (hbc : c≤b)
    (hs : a+b+c=gridWidth n) :
    (⟨n,a,b,c⟩ : Case) ∈ checkedCases := by
  have ht : n-1 < 28 := by omega
  unfold checkedCases
  refine List.mem_flatMap.mpr ⟨n-1,List.mem_range.mpr ht,?_⟩
  have hn' : n-1+1=n := by omega
  simp only [hn']
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_filterMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  have hs' : gridWidth n-a-b=c := by omega
  simp [hs',show a+b ≤ gridWidth n by omega,hbc]

theorem triple_bound {m a b c : ℕ} (h : a+b+c=m) :
    ∀ j, sortedTriple a b c j ≤ m := by
  intro j
  fin_cases j <;> simp [sortedTriple] <;> omega

theorem triple_law {m a b c : ℕ} (hm : 0<m) (h : a+b+c=m) :
    Triangle (param m (sortedTriple a b c)) := by
  constructor
  · intro j
    unfold param
    positivity
  · rw [Fin.sum_univ_three]
    simp only [param,sortedTriple]
    norm_num
    have hR : (a:ℝ)+(b:ℝ)+(c:ℝ)=m := by exact_mod_cast h
    rw [← add_div,← add_div,hR,div_self (show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne')]

theorem positive_width {n : ℕ} (hn : 1 ≤ n) : 0 < gridWidth n := by
  unfold gridWidth
  omega

/-- A positive check for each explicit integer case supplies all sorted
real-geometric panel comparisons. -/
theorem sorted_comparisons
    (h : ∀ r ∈ checkedCases, ∃ z, upperCheck r.n
      (gridCoords r.n (gridWidth r.n) (sortedTriple r.a r.b r.c)) z = true)
    (n a b c : ℕ) (hn : 1≤n) (hn₂ : n≤28) (hab : b≤a) (hbc : c≤b)
    (hs : a+b+c=gridWidth n) :
    ∃ G : Set ℂ, Panels G (n/500) (param (gridWidth n) (sortedTriple a b c)) (stamp n) ∧
      UpperTest G (budget - stamp n/500) := by
  obtain ⟨z,hz⟩ := h ⟨n,a,b,c⟩ (case_mem n a b c hn hn₂ hab hbc hs)
  have hm := positive_width hn
  exact ⟨_, certified_panel_grid n _ _ z hn hn₂ hm (triple_bound hs) (triple_law hm hs) hz⟩

end PlaneDiameter.UpperCases
