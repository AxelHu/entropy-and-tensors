import CriticalSlices.Forest

/-! Coding by nested compact cylinders. Their choice need not be measurable:
the subsequent proof uses outer probability only. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {A B : Type u} [Fintype A] [Fintype B] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {D : SIFS A E} {V S : Submodule ℝ E} {d δ η t R C : ℝ}
variable {X : Set E} {b : ℝ}
namespace Forest
variable (s : Forest D V d b)

instance inhabited (i : ℕ) : Nonempty (s.alph i) :=
  Fintype.card_pos_iff.mp <| Nat.cast_pos.mp <| (Real.exp_pos _).trans_le (s.size i)

abbrev Path := ∀ i, s.alph i

def tree (i : ℕ) (v : List A) := s.node i (D.rot v) (D.rot_mem v)

def stem (x : s.Path) : ℕ → List A
  | 0 => []
  | n+1 => let v := stem x n; v ++ (s.tree n v).word (x n)

lemma scale (x : s.Path) (n : ℕ) : D.rat (s.stem x n) = s.time.r n := by
  induction n with
  | zero => simp [stem,SIFS.rat]
  | succ n ih => rw [stem,D.rat_append,ih,Sprout.ratio,s.time.r_succ]

lemma agree {x y : s.Path} {n : ℕ} (h : ∀ i < n, x i = y i) : s.stem x n = s.stem y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stem,stem,ih (fun i hi => h i (by omega)),h n (by omega)]

lemma code (hk : IsCompact X) (hn : X.Nonempty) (hx : X = ⋃ a, D.letter a '' X) :
    ∃ F : s.Path → E, (∀ x, F x ∈ X) ∧
      ∀ (x : s.Path) n, ∃ y : E, ‖y‖ ≤ (D.radius:ℝ) ∧
        F x = (s.stem x n).foldr D.letter y := by
  have ha (a) : Set.MapsTo (D.letter a) X X :=
    fun x h => hx.ge (Set.mem_iUnion.mpr ⟨a,_,h,rfl⟩)
  have hb : ∀ x ∈ X, ‖x‖ ≤ (D.radius:ℝ) := by
    obtain ⟨x,h,hm⟩ := hk.exists_isMaxOn hn continuous_norm.continuousOn
    obtain ⟨a,y,hy,e⟩ := Set.mem_iUnion.mp (hx.le h)
    have hh : ‖x‖ ≤ (D.radius:ℝ) := by
      have he : x = D.trn [a] + D.rat [a] • D.rot [a] y := e.symm.trans (D.act [a] y)
      have hi := he.symm ▸ norm_add_le (D.trn [a]) (D.rat [a] • D.rot [a] y)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (rat_pos D _),LinearIsometryEquiv.norm_map] at hi
      by_contra! h'
      have hh' := mul_pos (sub_pos.mpr (rat_lt D [a] (by simp))) (sub_pos.mpr h')
      linarith only [hi,D.trn_cap [a],mul_le_mul_of_nonneg_left
        (show ‖y‖ ≤ ‖x‖ from hm hy) (rat_pos D [a]).le,hh']
    exact fun z hz => (show ‖z‖ ≤ ‖x‖ from hm hz).trans hh
  have he (x : s.Path) : ∃ z ∈ X,
      ∀ n, ∃ y ∈ X, z = (s.stem x n).foldr D.letter y := by
    let t (n : ℕ) := (fun y => (s.stem x n).foldr D.letter y) '' X
    have h (n : ℕ) : IsCompact (t n) := by
      apply hk.image
      simp_rw [D.act]
      fun_prop
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
      (by
        intro i
        rintro _ ⟨y,hy,rfl⟩
        simp only [stem,List.foldr_append]
        exact ⟨_,word_maps ha _ hy,rfl⟩)
      (fun _ => hn.image _) (h 0) (fun i => (h i).isClosed)
    have h₀ : z ∈ X := by simpa [t,stem] using Set.mem_iInter.mp hz 0
    refine ⟨z,h₀,fun n => ?_⟩
    obtain ⟨y,hy,hy'⟩ := Set.mem_iInter.mp hz n
    exact ⟨y,hy,hy'.symm⟩
  choose F hF h using he
  refine ⟨F,hF,fun x n => ?_⟩
  obtain ⟨y,hy,hy'⟩ := h x n
  exact ⟨y,hb y hy,hy'⟩

end Forest
end FixedSlices
