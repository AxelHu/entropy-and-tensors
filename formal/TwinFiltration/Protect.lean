import TwinFiltration.Switch

/-! The tensor exchange lemma, first with one protected input.
Suppression of all highly divisible contributions needs just one fixed
annihilator; no expanding sum of subsets is needed. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  {W : Type*} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution

def Vanishes (T : MultilinearMap ℤ X W) (U : ∀ i, Submodule ℤ (X i)) :=
  ∀ x, (∀ i, x i ∈ U i) → T x = 0

lemma later {a b : ℕ} {z : W} (e : a ≤ b) (h : p^a • z = 0) : p^b • z = 0 := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' e
  rw [pow_add,mul_smul,h,smul_zero]

lemma on_short (hz : Vanishes T U) (hx : ∀ i, x i ∈ depth p m (U i))
    (hl : m * Fintype.card ι ≤ l) : p^l • T x = 0 := by
  apply later hl
  rw [← all_scale]
  exact hz _ hx

lemma protected_one (hz : Vanishes T U) (hu : Fintype.card ι ≤ 2*u) (i : ι)
    (hx : p^l • x i ∈ (U i).map (scale p (2*(u*m))))
    (hs : ∀ j, j ≠ i → x j ∈ depth p m (U j)) : p^l • T x = 0 := by
  classical
  obtain ⟨v,hv,e⟩ := hx
  change p^(2*(u*m)) • v = p^l • x i at e
  calc
    _ = T (update x i (p^l • x i)) := by rw [coord,update_eq_self]
    _ = p^(2*(u*m)) • T (update x i v) := by rw [← e,coord]
    _ = 0 := by
      refine on_short (m:=m) hz ?_ (by nlinarith)
      intro j
      by_cases h : j = i
      · subst j;rw [update_self];exact (U i).nsmul_mem hv _
      rw [update_of_ne h];exact hs j h

def deep (p d : ℕ) (X : Type*) [AddCommGroup X] :=
  LinearMap.range (scale p d : X →ₗ[ℤ] X)

lemma high_vanish (hz : Vanishes T U) (hu : Fintype.card ι ≤ 2*u) (i : ι)
    (hx : p^l • x i ∈ (U i).map (scale p (2*(u*m))))
    (hhigh : ∀ j, j ≠ i → x j ∈ high p m d (U j))
    (he : p^(l+d) • x i = 0) : p^l • T x = 0 := by
  classical
  have h : ∀ j, ∃ b : X j, (j = i → b = x j) ∧
      (j ≠ i → b ∈ depth p m (U j)) ∧ x j - b ∈ deep p d (X j) := by
    intro j
    by_cases h : j = i
    · exact ⟨x j,fun _ => rfl,fun k => (k h).elim,by simp⟩
    obtain ⟨b,hb,a,ha,e⟩ := Submodule.mem_sup.mp (hhigh j h)
    exact ⟨b,fun k => (h k).elim,fun _ => hb,by rw [←e,add_sub_cancel_left];exact ha⟩
  choose b hb hs hd using h
  have z : p^l • T b = 0 := protected_one hz hu i (by rw [hb i rfl];exact hx) hs
  refine Eq.trans ?_ z
  refine unchanged (P:=fun j v => (j = i → v = x j) ∧ x j - v ∈ deep p d (X j))
    (f:=fun y => p^l • T y) (fun j => ⟨fun _ => rfl,by simp⟩) (fun j => ⟨hb j,hd j⟩) ?_
  intro y hy j a ha
  by_cases h : j = i
  · rw [ha.1 h,←(hy j).1 h,update_eq_self]
  have dv : y j - a ∈ deep p d (X j) := by
    simpa only [sub_sub_sub_cancel_left] using (deep p d (X j)).sub_mem ha.2 (hy j).2
  obtain ⟨v,ev⟩ := dv
  change p^d • v = y j - a at ev
  have r : p^(l+d) • (update y j v) i = 0 := by
    rw [update_of_ne (Ne.symm h),(hy i).1 rfl,he]
  change p^l • T y = p^l • T (update y j a)
  rw [←sub_eq_zero,←smul_sub]
  have s := T.map_update_sub y j (y j) a
  rw [update_eq_self] at s
  rw [←s,←ev,coord,←mul_smul,←pow_add]
  exact powered _ _ i _ r

end
end TwinFiltration.Tensor
