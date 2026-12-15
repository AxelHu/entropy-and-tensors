import PricedCover.Stair

/-! Every power price is a deadline and every legal ordering gives
feasible deadlines. For uniform step lengths this yields an exact optimum. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [Fintype V] (d : I → V → ℕ)

def allDone (i : I) (v : V) := finish (flat d) level (i,v)

lemma arrivals_cost (w : I → ℕ) (h : Respect d w) :
    2 * (∑ i, ∑ v, w i * allDone d i v) = target (flat d) := by
  rw [←target_eq _ (level_inj (V:=I × V))]
  unfold score
  rw [Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro v _
  rcases h i v with e|e
  · simp [allDone,finish,flat,e]
  simp [allDone,flat,e]

lemma arrivals_upper (q : ℕ) (e : I → V)
    (h : ∀ i, d i (e i) ≠ 0 → priority i (e i) ≤ q) :
    demand d e ≤ workload (flat d) level q := by
  unfold workload
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  by_cases b : d i (e i) = 0
  · simp [height,finish,b]
  rw [height,workload_hits _ _ _ b]
  exact workload_mono (d i) (priority i) (h i b)

theorem arrival_cover [Nonempty I] : PowerCover (demand d) (allDone d) := by
  intro e
  let D := univ.filter fun i => d i (e i) ≠ 0
  by_cases nz : D.Nonempty
  · obtain ⟨i,hi,mx⟩ := exists_max_image D (fun j => priority j (e j)) nz
    have h := (mem_filter.mp hi).2
    refine ⟨i,?_⟩
    rw [allDone,workload_hits _ _ _ (show flat d (i,e i) ≠ 0 from h)]
    exact arrivals_upper d _ e (fun j hj => mx j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨i,?_⟩
  have h : demand d e = 0 := by
    apply sum_eq_zero
    intro j _
    have z : d j (e j) = 0 := by
      by_contra nn;exact nz ⟨j,mem_filter.mpr ⟨mem_univ _,nn⟩⟩
    simp [height,finish,z]
  rw [h];exact Nat.zero_le _

lemma add_baseline {a : I → V → ℕ} (h : AddCover (demand d) a) (z : Reserves a) :
    ∀ i v, height d i v ≤ a i v := by
  classical
  choose e he using z
  intro i v
  let y := update e i v
  have l := single_le_sum (f:=fun j => height d j (y j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  have le := l.trans (h y)
  rw [sum_eq_single_of_mem i (mem_univ _) (by
    intro j _ hj;simp [y,update_of_ne hj,he])] at le
  simpa [y] using le

theorem add_min (big : cost (height d) ≤ Fintype.card V)
    {a : I → V → ℕ} (h : AddCover (demand d) a) :
    cost (height d) ≤ cost a := by
  by_cases z : cost a < Fintype.card V
  · exact sum_le_sum fun i _ => sum_le_sum fun v _ =>
      add_baseline d h (reserves_of_cost z) i v
  exact big.trans (le_of_not_gt z)

end
end PricedCover
