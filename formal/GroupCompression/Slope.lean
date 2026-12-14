import GroupCompression.Amortize

/-! Quotient widths tensorize for maps preserving binary joins in each variable. -/
noncomputable section
namespace GroupCompression
variable {L M N I : Type*} [Lattice L] [Lattice M] [Lattice N] [Finite I] [Nonempty I]
  [Finite L] [Finite M] {a z : L} {b y : M} {c w : N} {f : L → M → N}
  {l : Scale L} {m : Scale M} {X : I → L} {Y : I → M} {r u : ℝ}

theorem speed (s : Scale N) (hf : Pairing f) (top : f a b = c)
    (bot : f z b = w) (bot' : f a y = w) (zero : f z y = w)
    (hx : Wide l z a X r) (hY : Wide m y b Y u) :
    (r+u-1) * (s.w c - s.w w) ≤ avg (fun i => s.w (f (X i) (Y i)) - s.w w) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hz := (hx.1 i).1.trans (hx.1 i).2
  have hy := (hY.1 i).1.trans (hY.1 i).2
  have hb (j : I) : w ≤ f (X j) (Y j) :=
    zero.symm.le.trans (hf.mono (hx.1 j).1 (hY.1 j).1)
  have hp := avg_le (fun j => sub_nonneg.mpr (s.strict.monotone (hb j)))
  rw [avg_const] at hp
  have hw := zero.symm.le.trans ((hf.mono hz hy).trans_eq top)
  rcases hw.eq_or_lt with he|hw
  · rwa [← he,sub_self,mul_zero]
  have hz' : z < a := lt_of_le_of_ne hz (fun he => hw.ne (bot.symm.trans (he ▸ top)))
  have hy' : y < b := lt_of_le_of_ne hy (fun he => hw.ne (bot'.symm.trans (he ▸ top)))
  by_contra! he
  let β := (s.w c - s.w w) + avg (fun i => s.w (f (X i) (Y i)) - s.w w)
  let α := (r+u)*(s.w c - s.w w)
  have hβα : β < α := by unfold β α; linarith
  obtain ⟨t,ht,hu,hd⟩ := gain hβα (add_nonneg (sub_nonneg.mpr (s.strict hw).le) hp)
  obtain ⟨B,hB⟩ := budget_bound l m s ht hu hz' hy' hw top
  let d := (1-t)*α + Real.log t * β
  let b₀ := budget l m s t (Flag.init hz) (Flag.init hy) (Flag.init hw.le)
  have seq (n : ℕ) : ∃ (F : Flag z a) (G : Flag y b) (H : Flag w c),
      Covers f F G H ∧ b₀ + (n:ℝ)*d ≤ budget l m s t F G H := by
    induction n with
    | zero =>
      exact ⟨_,_,_,covers_init hf hz hy hw.le top bot bot', by simp [b₀]⟩
    | succ n ih =>
      obtain ⟨F,G,H,hC,hn⟩ := ih
      obtain ⟨j,hj⟩ := budget_step l m s ht hu hz' hy' hw hf top zero hx hY F G H
      refine ⟨_,_,_,hC.step hf (X j) (Y j),?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (add_le_add_left hn d).trans hj
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-b₀)/d)
  obtain ⟨F,G,H,hF,hg⟩ := seq n
  linarith [hB F G H hF,(div_lt_iff₀ hd).mp hn]

omit [Finite L] [Finite M] in
lemma Pairing.cut (hf : Pairing f) (D : N) : Pairing (fun x y => f x y ⊔ D) where
  left x y p := by rw [hf.left]; simp [sup_left_comm,sup_comm]
  right x p q := by rw [hf.right]; simp [sup_left_comm,sup_comm]

theorem pair_wide (s : Scale N) (hf : Pairing f) (top : f a b = c)
    (bot : f z b = w) (bot' : f a y = w) (zero : f z y = w)
    (hx : Wide l z a X r) (hY : Wide m y b Y u) :
    Wide s w c (fun i => f (X i) (Y i)) (r+u-1) := by
  refine ⟨fun i => ⟨zero.symm.le.trans (hf.mono (hx.1 i).1 (hY.1 i).1),
    (hf.mono (hx.1 i).2 (hY.1 i).2).trans_eq top⟩,?_⟩
  intro D hd he
  have h := speed s (hf.cut D)
    (show f a b ⊔ D = c by rw [top,sup_eq_left.mpr he])
    (show f z b ⊔ D = D by rw [bot,sup_eq_right.mpr hd])
    (show f a y ⊔ D = D by rw [bot',sup_eq_right.mpr hd])
    (show f z y ⊔ D = D by rw [zero,sup_eq_right.mpr hd]) hx hY
  refine h.trans (avg_le (fun i => ?_))
  dsimp
  rw [inf_comm]
  linarith [s.modular (f (X i) (Y i)) D]

end GroupCompression
