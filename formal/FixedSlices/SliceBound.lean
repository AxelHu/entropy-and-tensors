import FixedSlices.Cheap

/-! A dimension bound for the parameter set of all large fibres, without
measurability assumptions on the set of parameters. -/
noncomputable section
namespace FixedSlices
open Filter Topology Finset MeasureTheory Metric SimilarityDimension
open scoped Classical
variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {a b R T : ℝ} {Y : Set N}


variable [Nonempty M] {X : Set M} (f : M → N)

lemma slice_expensive (hk : IsCompact X)
    (hl : ∀ x y, dist (f x) (f y) ≤ dist x y) (hR : 0 < R)
    (ha : 0 < a) (hb : 0 < b) (hd : dimH X < ENNReal.ofReal (a+b))
    (h : ∀ y ∈ Y, ¬ Cheap {x ∈ X | f x = y} R b) :
    dimH Y ≤ ENNReal.ofReal a := by
  apply cheap_upper ha
  intro T hT
  have hp : 0 < (4:ℝ)^a := by positivity
  obtain ⟨z,r,s,hr,hs,hc⟩ := compact_balls hk (add_pos ha hb) hd
    (lt_min hR (show 0 < T/4 by positivity)) (inv_pos.mpr hp)
  let c (i : ℕ) := (4*r i)^a
  let w (i : ℕ) := (r i)^b
  have hg (y : N) (hy : y ∈ Y) :
      1 ≤ ∑ i ∈ s, w i * (if y ∈ closedBall (f (z i)) (r i) then 1 else 0) := by
    by_contra! hm
    let j := s.filter (fun i => y ∈ closedBall (f (z i)) (r i))
    refine h y hy ⟨z,r,j,fun i => ⟨(hr i).1,(hr i).2.trans (min_le_left _ _)⟩,?_,?_⟩
    · rintro x ⟨hx,rfl⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨hi,hd⟩ := Set.mem_iUnion.mp hi
      have he := mem_closedBall.mpr ((hl x (z i)).trans (mem_closedBall.mp hd))
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hi,he⟩,hd⟩⟩
    · simpa only [j,sum_filter,w,mul_ite,mul_one,mul_zero] using hm
  have ht : ∑ i ∈ s, w i * c i < 1 := by
    have eq (i) : w i * c i = 4^a * r i ^ (a+b) := by
      unfold w c
      rw [Real.rpow_add (hr i).1,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (hr i).1.le]
      ring
    simp_rw [eq]
    rw [←mul_sum]
    exact (mul_lt_mul_of_pos_left hc hp).trans_eq (mul_inv_cancel₀ hp.ne')
  obtain ⟨t,_,ht',hc'⟩ := weighted (fun i => f (z i)) r c s
    (fun i => Real.rpow_nonneg (mul_nonneg (by norm_num) (hr i).1.le) _)
    (fun i => (hr i).2) w (fun i _ => Real.rpow_pos_of_pos (hr i).1 _) hg ht
  refine ⟨fun i => f (z i),fun i => 4*r i,t,fun i => ?_,ht',hc'⟩
  have he := (hr i).2.trans (min_le_right _ _)
  exact ⟨mul_pos (by norm_num) (hr i).1,by linarith⟩

theorem slice_bound (hk : IsCompact X)
    (hl : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (ha : 0 < a) (hb : 0 < b) (hd : dimH X < ENNReal.ofReal (a+b))
    (h : ∀ y ∈ Y, ENNReal.ofReal b < dimH {x ∈ X | f x = y}) :
    dimH Y ≤ ENNReal.ofReal a := by
  let L (n : ℕ) := 1 / ((n:ℝ)+1)
  let Z (n : ℕ) := {y | ¬ Cheap {x ∈ X | f x = y} (L n) b}
  have hi : Y ⊆ ⋃ n, Z n := by
    intro y hy
    by_contra hm
    have ho := fun n => not_not.mp (show ¬ ¬ Cheap {x ∈ X | f x = y} (L n) b from
      fun he => hm (Set.mem_iUnion.mpr ⟨n,he⟩))
    apply (h _ hy).not_ge
    apply cheap_upper hb
    intro R hR
    have he : Tendsto L atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := (he.eventually_lt_const hR).exists
    exact cheap_mono (ho n) hn.le
  refine (dimH_mono hi).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun n => slice_expensive f hk hl (R:=L n) (by unfold L;positivity)
    ha hb hd (fun _ hy => hy)

end FixedSlices
