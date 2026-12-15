import FixedSlices.Pack

/-! Exact recovery of all letters from one natural-scale output cell. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


namespace Pack
variable [Nonempty B] {D : SIFS A E} (p : Pack D B) {n : ℕ}

lemma L (w : W B n) : p.sys.L w = p.r ^ n := by
  rw [p.sys.L_prod]
  simp [sys]

lemma cons (w : W B (n+1)) : p.sys.B w = p.map (w 0) (p.sys.B (fun i : Fin n => w i.succ)) := by
  rw [←p.letter,SIFS.B,List.ofFn_succ,SIFS.trn]
  rfl

lemma bounded (w : W B n) : ‖p.sys.B w‖ ≤ (D.radius:ℝ) := by
  induction n with
  | zero => simp [SIFS.B,SIFS.trn]
  | succ n ih => rw [p.cons];exact p.bound _ (ih _)

lemma recover (w v : W B n)
    (h : ‖p.sys.B w - p.sys.B v‖ ≤ p.r^n * (finrank ℝ E:ℝ)) : w = v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let x : W B n := fun i => w i.succ
    let y : W B n := fun i => v i.succ
    rw [p.cons w,p.cons v,pow_succ',mul_assoc] at h
    have he : w 0 = v 0 := by
      by_contra hn
      have hh := p.spread hn (p.bounded x) (p.bounded y)
      have hm : p.r^n * (finrank ℝ E:ℝ) ≤ (finrank ℝ E:ℝ) :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ p.pos.le p.small.le)
      exact (hh.trans_le h).not_ge
        (mul_le_mul_of_nonneg_left (hm.trans (by linarith)) p.pos.le)
    rw [he,p.distance] at h
    have ht : x = y := ih _ _ (le_of_mul_le_mul_left h p.pos)
    funext i
    exact Fin.cases he (fun j => congrFun ht j) i

variable [FiniteDimensional ℝ E]

lemma recover_Q : Function.Injective (p.sys.Q (n:=n)) := by
  intro w v h
  have ht : cellAt (p.r^n) (p.sys.B w) = cellAt (p.r^n) (p.sys.B v) := by
    simpa only [SIFS.Q,SIFS.P,p.L,cellAt] using h
  exact p.recover w v (cell_bound (pow_pos p.pos n) ht)

lemma read (n : ℕ) : p.sys.reading n = n*Real.log (Fintype.card B) := by
  have h : p.sys.L (n:=n) = fun _ => p.r^n := funext p.L
  have he : (p.sys.law n).H (finer p.sys.L p.sys.Q) = (p.sys.law n).H id :=
    (p.sys.law n).H_congr fun x y => ⟨fun e => p.recover_Q (Prod.mk.inj e).2,
      fun e => congrArg _ (show x = y from e)⟩
  rw [SIFS.reading,CE,he,h,H_const,sub_zero]
  exact (words_H (uniform B) uniform_pos n).trans (by rw [uniform_H])

lemma s : p.sys.s = Real.log (Fintype.card B) := by
  refine tendsto_nhds_unique p.sys.reading_limit ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [p.read,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

end Pack
end FixedSlices
