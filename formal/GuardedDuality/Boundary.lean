import GuardedDuality.Lift

/-! # Exact costs and a gap for the closed entropic cone

The topology is the product topology on the whole finite rank table.
The tests defining almost-entropicity carry no access constraints.
-/
namespace GuardedDuality.Channel
open SecretForcing
open scoped Classical
noncomputable section

variable {α K Ω : Type} {d : α}

def Connected (f : Shares α K Ω) (d : α) : Prop :=
  ∀ x, x ≠ d → ∃ S, d ∉ S ∧ Hides f S ∧ Reads f (insert x S)

def entropic (α : Type) : Set (Set α → ℝ) :=
  {h | ∃ (X B : Type) (_ : Fintype X) (u : Law X) (ξ : α → X → B) (k : ℝ),
    0 ≤ k ∧ ∀ S, h S = k * u.H ξ S}

def Almost (r : Rank α) : Prop := r.h ∈ closure (entropic α)

lemma Almost.mmrv_minor {s : Rank α} (h : Almost s)
    (F : Set α) {f : Point → α} (inj : Function.Injective f) :
    0 ≤ mmrv (profile (s.contract F) f) := by
  let L (r : Set α → ℝ) : Profile := fun S => r (slots f S ∪ F) - r F
  have c : Continuous L := continuous_pi fun _ =>
    (continuous_apply _).sub (continuous_apply _)
  have t : entropic α ⊆ {r | 0 ≤ mmrv (L r)} := by
    rintro r ⟨X,B,_,u,ξ,k,pos,e⟩
    have same (S) : L r S = k * profile ((u.rank ξ).contract F) f S := by
      change r (slots f S ∪ F) - r F = k * (u.H ξ (slots f S ∪ F) - u.H ξ F)
      rw [e,e,mul_sub]
    have a := mul_nonneg pos (u.mmrv_nonnegative ξ F inj)
    change 0 ≤ mmrv (L r)
    unfold mmrv at a ⊢
    simp only [same]
    linarith only [a]
  exact closure_minimal t (isClosed_le continuous_const (mmrv_continuous.comp c)) h

def Realizes (v : Set α → ℝ) (s : Rank α) (d : α) : Prop :=
  ∀ S, s.c {d} S = v S

def TightAt (v : Set α → ℝ) (d : α) (C : ℝ) : Prop :=
  (∃ s : Rank α, Realizes v s d ∧ ∀ i, s.h {i} ≤ C) ∧
    ∀ s : Rank α, Realizes v s d → ∃ i, i ≠ d ∧ C ≤ s.h {i}

def More (s : Rank α) (d : α) (C : ℝ) := ∃ i, i ≠ d ∧ C < s.h {i}

structure Boundary (r : Rank α) (d : α) (C : ℝ) : Prop where
  one : r.h {d} = 1
  whole : r.c {d} {d}ᶜ = 0
  caps : ∀ i, r.h {i} ≤ C
  primal : TightAt (r.c {d}) d C
  dual : TightAt (opposite r d) d C
  strict : ∃ ε : ℝ, 0 < ε ∧
    (∀ (G : Type) [Group G] [Finite G] (N : α → Subgroup G) {b : ℝ} (hb : 1 < b),
       (∀ i, (N i).Normal) → Same r (Coset.rank N hb) {d} →
         More (Coset.rank N hb) d (C + ε)) ∧
    (∀ s : Rank α, Almost s → Realizes (opposite r d) s d → More s d (C + ε))

variable {r s : Rank α} {C : ℝ}

lemma other (one : s.h {d} = 1) (big : 1 < C) (h : ∃ i, C ≤ s.h {i}) :
    ∃ i, i ≠ d ∧ C ≤ s.h {i} := by
  obtain ⟨i,t⟩ := h
  exact ⟨i,by rintro rfl; exact big.not_ge (t.trans one.le),t⟩

lemma same_one (one : r.h {d} = 1) (e : Same r s {d}) : s.h {d} = 1 := by
  simpa [one] using (e ∅).symm

lemma dual_one (whole : r.c {d} {d}ᶜ = 0) (e : Realizes (opposite r d) s d) :
    s.h {d} = 1 := by simpa [opposite,whole] using e ∅

lemma no_cap (one : s.h {d} = 1) (big : 1 < C) (h : (∀ i, s.h {i} ≤ C) → False) :
    More s d C := by
  by_contra! u
  apply h
  intro i
  by_cases b : i = d
  · rw [b,one]; exact big.le
  exact le_of_not_gt fun t => u ⟨i,b,t⟩

theorem at_boundary [Fintype α] {g : Sheet α} {H q : ℝ} {f : Point → α}
    {o E : Set α} (big : 1 < C)
    (one : r.h {d} = 1) (whole : r.c {d} {d}ᶜ = 0) (caps : ∀ i, r.h {i} ≤ C)
    (tight : ∀ s : Rank α, Same r s {d} → ∃ i, C ≤ s.h {i})
    (inj : Function.Injective f) (hd : Disjoint (slots f Finset.univ) E)
    (plan : g.Plan o f (target q) H 128) (amp : g.Amplifies r {d} E C)
    (hq : 1 < q) (hQ : q ≤ 128) : Boundary r d C := by
  refine ⟨one,whole,caps,⟨⟨r,fun _ => rfl,caps⟩,?_⟩,
    ⟨⟨Dual.rank r,?_,fun i => (Dual.single_le r i).trans (caps i)⟩,?_⟩,?_⟩
  · intro s e
    have a : Same r s {d} := fun S => (e S).symm
    exact other (same_one one a) big (tight s a)
  · intro S
    by_cases h : d ∈ S
    · rw [trivial_read _ h,opposite,if_pos h]
    · rw [Dual.access r d S h,one,opposite,if_neg h]
  · intro s e
    obtain ⟨i,t⟩ := tight (Dual.rank s) (opposite_same whole e)
    exact other (dual_one whole e) big ⟨i,t.trans (Dual.single_le s i)⟩
  obtain ⟨⟨x,hx,A⟩,⟨y,hy,B⟩⟩ := strict_gaps whole inj hd plan amp hq hQ
  have u := lt_min hx hy
  have t := lt_trans big (lt_add_of_pos_right C u)
  refine ⟨min x y,u,?_,?_⟩
  · intro G _ _ N b hb hn same
    exact no_cap (same_one one same) t (fun h =>
      A _ (fun S => (same S).symm) (Normal.conditioned hb N hn E f)
        (fun i => (h i).trans (add_le_add le_rfl (min_le_left _ _))))
  · intro s ae opp
    exact no_cap (dual_one whole opp) t (fun h =>
      B _ opp (ae.mmrv_minor _ inj)
        (fun i => (h i).trans (add_le_add le_rfl (min_le_right _ _))))

end
end GuardedDuality.Channel
