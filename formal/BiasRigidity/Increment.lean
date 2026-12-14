import BiasSpectrum.Incidence

/-! A slot increment depends only on disjoint slots. A block of
positions not covered by a single live incident slot forces zero. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

def strip (D : Finset κ) (x : ∀ s, H s) : ∀ s, H s :=
  fun t => if Disjoint D t.val then x t else 0

lemma miss (hp : Form P) (i : κ) (x : ∀ s, H s)
    (h : ∀ t : Slot κ, i ∈ t.val → x t = 0) : P x = 0 := by
  let l := packHom (fun y => P (incident i x y)) (hp i x)
  have he : incident i x 0 = x := by
    funext t
    by_cases ht : i ∈ t.val <;> simp [incident,ht,h]
  exact (congrArg P he.symm).trans (map_zero l)

lemma strip_single {s : Slot κ} {i : κ} (hi : i ∈ s.val) (v : H s)
    (x : ∀ t, H t) : incident i x (Pi.single s v) = strip {i} x + Pi.single s v := by
  funext t
  by_cases he : t = s
  · subst t;simp [incident,strip,hi]
  by_cases ht : i ∈ t.val <;> simp [incident,strip,ht,he]

lemma increment_one (hp : Form P) {s : Slot κ} {i : κ} (hi : i ∈ s.val)
    (v : H s) (x : ∀ t, H t) :
    P (x + Pi.single s v) - P x =
    P (strip {i} x + Pi.single s v) - P (strip {i} x) := by
  have h := hp i x x (Pi.single s v)
  have he : incident i x (x + Pi.single s v) = x + Pi.single s v := by
    funext t
    by_cases ht : i ∈ t.val
    · exact if_pos ht
    have ht' : t ≠ s := fun e => ht (e.symm ▸ hi)
    simp [incident,ht,ht']
  have hh : incident i x x = x := by funext;simp [incident]
  rw [he,hh,strip_single hi] at h
  rw [h,miss hp i (strip {i} x) (fun t ht => by simp [strip,ht])]
  abel

lemma increment (hp : Form P) {s : Slot κ} (v : H s) (x : ∀ t, H t) :
    P (x + Pi.single s v) - P x = P (strip s.val x + Pi.single s v) := by
  have h : ∀ D : Finset κ, D ⊆ s.val → P (x + Pi.single s v) - P x =
      P (strip D x + Pi.single s v) - P (strip D x) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _;rw [show strip ∅ x = x from by funext;simp [strip]]
    | @insert i D _ ih =>
      intro hi
      obtain ⟨hi,hd⟩ := Finset.insert_subset_iff.mp hi
      have he : strip {i} (strip D x) = strip (insert i D) x := by
        funext t
        simp only [strip,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
        split_ifs <;> simp_all
      rw [ih hd,increment_one hp hi,he]
  obtain ⟨i,hi⟩ := s.property
  rw [h s.val (Finset.Subset.refl _),miss hp i (strip s.val x) (fun t ht =>
    if_neg (fun hd => Finset.disjoint_left.mp hd hi ht)),sub_zero]

variable [Fintype κ]

lemma uncovered (hp : Form P) (s : Slot κ) (i : κ) (z : ∀ t, H t)
    (hn : ∀ t : Slot κ, s.val ⊆ t.val → z t = 0)
    (hz : ∀ t : Slot κ, i ∉ t.val → ¬Disjoint s.val t.val → z t = 0) : P z = 0 := by
  let l := packHom (fun y => P (incident i z y)) (hp i z)
  have he : P z = l z := congrArg P (show z = incident i z z from by funext;simp [incident])
  rw [he,←Finset.univ_sum_single z,map_sum]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : s.val ⊆ t.val
  · rw [hn t ht,Pi.single_zero,map_zero]
  obtain ⟨j,hj,hjt⟩ := Finset.not_subset.mp ht
  apply miss hp j
  intro a ha
  have ne : a ≠ t := fun e => hjt (e ▸ ha)
  by_cases hi : i ∈ a.val
  · simp [incident,hi,ne]
  exact (if_neg hi).trans (hz a hi (fun hd => Finset.disjoint_left.mp hd hj ha))

end
end BiasRigidity
