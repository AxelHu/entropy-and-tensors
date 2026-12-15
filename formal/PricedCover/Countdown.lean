import PricedCover.Potential

/-! Derandomized deadline schedule for arbitrary quota vectors. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [Fintype V] [Nonempty I]

omit [Fintype V] [DecidableEq I] [Nonempty I] in
lemma positive_hit (h : I → V → ℕ) (e : I → V) (h₀ : 0 < Prices h e) :
    ∃ i, 0 < h i (e i) := by
  by_contra! b
  exact not_lt.mpr (sum_nonpos (fun i _ => b i)) h₀

omit [Fintype V] [Nonempty I] in
lemma tick_prices (h b : I → V → ℕ) (i : I) (m : ℕ)
    (supp : ∀ j v, residual h {i} j v = 0 → b j v = 0)
    (u : PowerCover (fun e => min m (Prices (residual h {i}) e)) b) :
    PowerCover (fun e => min (m + 1) (Prices h e)) (liftRound h b) := by
  intro e
  have le : Prices h e ≤ Prices (residual h {i}) e + 1 := by
    unfold Prices
    rw [lower_round h {i},sum_singleton]
    have e₀ : mark (h i (e i)) ≤ 1 := by simp [mark];split <;> omega
    exact Nat.add_le_add_left e₀ _
  obtain ⟨j,hj⟩ := u e
  change min m (Prices (residual h {i}) e) ≤ b j (e j) at hj
  by_cases nz : h j (e j) = 0
  · have z : residual h {i} j (e j) = 0 := by simp [residual,nz,mark]
    have q := supp _ _ z
    by_cases pos : 0 < Prices h e
    · obtain ⟨r,hr⟩ := positive_hit h e pos
      exact ⟨r, by simp only [liftRound,mark,if_neg hr.ne'];omega⟩
    exact ⟨j,by change min (m+1) (Prices h e) ≤ _;omega⟩
  exact ⟨j,by simp only [liftRound,mark,if_neg nz];omega⟩

lemma timed_cover (h : I → V → ℕ) (t : I → ℕ) (s : ∑ i, t i = m) :
    ∃ a, PowerCover (fun e => min (m+1) (Prices h e)) a ∧
      (∀ i v, h i v = 0 → a i v = 0) ∧
      (cost a : ℚ) ≤ ((m : ℚ)+1) * pot h t := by
  induction m generalizing h t with
  | zero =>
    have z (i : I) : t i = 0 :=
      Nat.eq_zero_of_le_zero ((single_le_sum (f:=t) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans s.le)
    refine ⟨fun i v => mark (h i v),?_,fun i v u => by simp [mark,u],?_⟩
    · intro e
      by_cases pos : 0 < Prices h e
      · obtain ⟨r,hr⟩ := positive_hit h e pos
        exact ⟨r,by simp [mark,hr.ne']⟩
      exact ⟨Classical.arbitrary I,by change min (0+1) (Prices h e) ≤ _;omega⟩
    · simp only [Nat.cast_zero,zero_add,one_mul,pot,pay,z,div_one,cost,Nat.cast_sum]
      exact sum_le_sum (fun i _ => sum_le_sum (fun v _ => Nat.cast_le.mpr (mark_le _)))
  | succ m ih =>
    obtain ⟨i,hi,drop⟩ := countdown h t (Nat.succ_pos _) s
    have r : ∑ j, tick t i j = m := by
      have e : ∑ j ∈ univ.erase i, tick t i j = ∑ j ∈ univ.erase i, t j :=
        sum_congr rfl (fun j hj => update_of_ne (mem_erase.mp hj).1 _ _)
      rw [←sum_erase_add _ _ (mem_univ i),e,tick,update_self]
      rw [←sum_erase_add _ _ (mem_univ i)] at s
      omega
    obtain ⟨b,hb,off,low⟩ := ih (residual h {i}) (tick t i) r
    refine ⟨liftRound h b,tick_prices h b i (m+1) off hb,?_,?_⟩
    · intro j v z
      have u : residual h {i} j v = 0 := by simp [residual,z,mark]
      simp [liftRound,off _ _ u,z,mark]
    · have eq : cost (liftRound h b) = cost b + ∑ j, active h j := by
        simp only [cost,active,liftRound,sum_add_distrib]
      rw [eq,Nat.cast_add,Nat.cast_sum,add_comm]
      rw [Nat.cast_succ] at drop ⊢
      exact (add_le_add le_rfl low).trans drop

end
end PricedCover
