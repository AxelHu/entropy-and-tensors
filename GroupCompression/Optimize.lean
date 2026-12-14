import GroupCompression.Slope

/-! Take the least maximizer, not just a maximal invariant subgroup. -/
noncomputable section
namespace GroupCompression
open Finset
variable {L I : Type*} [Lattice L] [Finite I] [Nonempty I]

def score (s : Scale L) (X : I → L) (d : ℝ) (A : L) :=
  d * avg (fun i => s.w (A ⊓ X i)) - (d-1)*s.w A

omit [Nonempty I] in
lemma score_super (s : Scale L) (X : I → L) {d : ℝ} (hd : 0 ≤ d) (A B : L) :
    score s X d A + score s X d B ≤ score s X d (A ⊔ B) + score s X d (A ⊓ B) := by
  have hh (i : I) : s.w (A ⊓ X i) + s.w (B ⊓ X i) ≤
      s.w ((A ⊔ B) ⊓ X i) + s.w ((A ⊓ B) ⊓ X i) := by
    rw [← s.modular, show A ⊓ X i ⊓ (B ⊓ X i) = A ⊓ B ⊓ X i by
      simp [inf_comm,inf_left_comm]]
    exact add_le_add_left (s.strict.monotone
      (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))) _
  have hh' := avg_le hh
  rw [avg_add,avg_add] at hh'
  unfold score
  linarith [mul_le_mul_of_nonneg_left hh' hd,
    congrArg (fun r : ℝ => (d-1)*r) (s.modular A B)]

def Best (f : L → ℝ) (U : L) : Prop :=
  (∀ V, f V ≤ f U) ∧ ∀ V, f U ≤ f V → U ≤ V

lemma best_exists [Finite L] [Nonempty L] (s : Scale L) (f : L → ℝ)
    (h : ∀ A B, f A + f B ≤ f (A ⊔ B) + f (A ⊓ B)) : ∃ U, Best f U := by
  classical
  letI := Fintype.ofFinite L
  obtain ⟨T,_,hT⟩ := exists_max_image univ f univ_nonempty
  let S := univ.filter (fun x => f T ≤ f x)
  obtain ⟨U,hU,e⟩ := exists_min_image S s.w ⟨T,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have htop := (mem_filter.mp hU).2
  have he (V : L) := (hT V (mem_univ _)).trans htop
  refine ⟨U,he,?_⟩
  intro V hv
  have hu : f T ≤ f (U ⊓ V) := by linarith [h U V,he (U ⊔ V)]
  have hi := e _ (mem_filter.mpr ⟨mem_univ _,hu⟩)
  have heq : U ⊓ V = U := (inf_le_left : U ⊓ V ≤ U).eq_or_lt.resolve_right
    (fun k => hi.not_gt (s.strict k))
  exact inf_eq_left.mp heq

lemma Best.strict {f : L → ℝ} {U V : L} (h : Best f U) (hv : V < U) : f V < f U :=
  lt_of_not_ge fun he => hv.not_ge (h.2 _ he)

lemma Wide.rate [Finite L] {s : Scale L} {z U : L} {X : I → L} {d : ℝ}
    (hu : z ≤ U) (hx : ∀ i, z ≤ X i)
    (opt : ∀ V, z ≤ V → V < U → score s X d V < score s X d U) :
    ∃ r : ℝ, d-1 < r*d ∧ Wide s z U (fun i => U ⊓ X i) r := by
  classical
  letI := Fintype.ofFinite L
  let S := univ.filter (fun V => z ≤ V ∧ V < U)
  let ratio := fun V => avg (fun i => s.w (U ⊓ X i) - s.w (V ⊓ X i)) / (s.w U - s.w V)
  have he : ∃ r : ℝ, d-1 < r*d ∧ ∀ V ∈ S, r ≤ ratio V := by
    by_cases h : S.Nonempty
    · obtain ⟨V,hV,e⟩ := exists_min_image S ratio h
      obtain ⟨hv,hw⟩ := (mem_filter.mp hV).2
      refine ⟨_,?_,e⟩
      have hs := opt V hv hw
      unfold score at hs
      unfold ratio
      rw [avg_sub,div_mul_eq_mul_div,lt_div_iff₀ (sub_pos.mpr (s.strict hw))]
      linarith
    · exact ⟨1,by linarith,fun v hv => (h ⟨v,hv⟩).elim⟩
  obtain ⟨r,hr,he⟩ := he
  refine ⟨r,hr,fun i => ⟨le_inf hu (hx i),inf_le_left⟩,?_⟩
  intro V hv hw
  simp_rw [← inf_assoc,inf_eq_left.mpr hw]
  rcases hw.eq_or_lt with rfl|hl
  · simp [avg_const]
  have v := he V (mem_filter.mpr ⟨mem_univ _,hv,hl⟩)
  exact (le_div_iff₀ (sub_pos.mpr (s.strict hl))).mp v

end GroupCompression
