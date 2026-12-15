import PricedCover.Exact

/-! The two endpoints: additive-demand covers and power covers.
At the latter endpoint we really split into single-label summands,
without permitting joint vanishing in a data and a tag slot. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I]

def together (I : Type) [Fintype I] : Family I := {univ}
def apart (I : Type) [Fintype I] [DecidableEq I] : Family I :=
  univ.image (fun i => {i})

omit [DecidableEq I] in
theorem together_valid [Nonempty I] : Valid (together I) := by
  simp [Valid,together,univ_nonempty]

theorem apart_valid [Nonempty I] : Valid (apart I) := by
  simp [Valid,apart,univ_nonempty]

omit [DecidableEq I] in
lemma together_gain (t : I → ℕ) : gain (together I) t = ∑ i, t i := by
  simp [gain,together]

lemma apart_gain (t : I → ℕ) : gain (apart I) t = univ.sup t := by
  simp [gain,apart,sup_image,Function.comp_def]

def AddCover (c : (I → V) → ℕ) (a : I → V → ℕ) : Prop := ∀ e, c e ≤ ∑ i, a i (e i)
def PowerCover (c : (I → V) → ℕ) (a : I → V → ℕ) : Prop := ∀ e, ∃ i, c e ≤ a i (e i)

omit [DecidableEq I] in
lemma add_iff (c : (I → V) → ℕ) (a : I → V → ℕ) :
    AddCover c a ↔ Covers (together I) c a := by
  simp only [AddCover,Covers,together_gain]

lemma power_iff [Nonempty I] (c : (I → V) → ℕ) (a : I → V → ℕ) :
    PowerCover c a ↔ Covers (apart I) c a := by
  simp only [PowerCover,Covers,apart_gain]
  constructor
  · intro h e
    obtain ⟨i,hi⟩ := h e
    exact hi.trans (le_sup (f:=fun j => a j (e j)) (mem_univ i))
  · intro h e
    obtain ⟨i,_,eq⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => a i (e i))
    exact ⟨i,(h e).trans_eq eq⟩

def Box (K : I → Obs p m V) (L : Obs p m (I → V)) (T : Form p m I V) : Prop :=
  ∀ x, (∀ i, x i ∈ K i) → ∀ z ∈ L, T x z = 0

def SliceAt (K : I → Obs p m V) (L : Obs p m (I → V))
    (j : Option I) (T : Form p m I V) : Prop :=
  match j with
  | none => ∀ x, ∀ z ∈ L, T x z = 0
  | some i => ∀ x, x i ∈ K i → ∀ z, T x z = 0

def Split (K : I → Obs p m V) (L : Obs p m (I → V)) (T : Form p m I V) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : J → Form p m I V),
    (∀ j, Multi (A j)) ∧ (∀ j, ∃ i, SliceAt K L i (A j)) ∧
    ∀ x z, T x z = ∑ j, A j x z

variable [Fintype V] [Nonempty I]
  {c : (I → V) → ℕ} {K : I → Obs p m V} {L : Obs p m (I → V)}

omit [Nonempty I] in
theorem box_decodes (h : Box K L (tensor c)) :
    Decodes K L (together I) (tensor c) := by
  refine ⟨Unit,inferInstance,fun _ => tensor c,fun _ => tensor_multi c,?_,?_⟩
  · intro u
    exact ⟨univ,mem_singleton_self _,fun x hx => h x (fun i => hx i (mem_univ _))⟩
  · simp

omit [Fintype V] in
theorem split_decodes {T : Form p m I V} (h : Split K L T) :
    Decodes K L (apart I) T := by
  obtain ⟨J,f,A,ha,hv,eq⟩ := h
  refine ⟨J,f,A,ha,?_,eq⟩
  intro j
  obtain ⟨i,hi⟩ := hv j
  cases i with
  | none =>
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨{i},mem_image.mpr ⟨i,mem_univ _,rfl⟩,fun x _ => hi x⟩
  | some i =>
    exact ⟨{i},mem_image.mpr ⟨i,mem_univ _,rfl⟩,
       fun x hx z _ => hi x (hx i (mem_singleton_self _)) z⟩

variable [NeZero p]

omit [Nonempty I] in
lemma from_add (hp : p.Prime) {a : I → V → ℕ} (h : AddCover c a) :
    Box (fun i => coord p m (a i)) ⊤ (tensor c) := by
  intro x hx z _
  apply sum_eq_zero
  intro e _
  have w := edge_kill (m:=m) hp c e univ a (fun _ => 0) (h e)
  rw [zero_coord] at w
  exact w x (fun i _ => hx i) z Submodule.mem_top

omit [Nonempty I] in
lemma from_power (hp : p.Prime) {a : I → V → ℕ} (h : PowerCover c a) :
    Split (fun i => coord p m (a i)) ⊤ (tensor c) := by
  refine ⟨I → V,inferInstance,edge c,edge_multi c,fun e => ?_,fun _ _ => rfl⟩
  obtain ⟨i,hi⟩ := h e
  refine ⟨some i,?_⟩
  intro x hx z
  have w := edge_kill (m:=m) hp c e {i} a (fun _ => 0) (by simpa using hi)
  rw [zero_coord] at w
  exact w x (by simpa using hx) z Submodule.mem_top

theorem box_exact (hp : p.Prime) (hc : ∀ d, c d ≤ m) (B : ℕ) :
    (∃ K : I → Obs p m V, ∃ L : Obs p m (I → V),
      Box K L (tensor c) ∧ volume K L ≤ B) ↔
    ∃ a, AddCover c a ∧ p^(cost a) ≤ B := by
  constructor
  · rintro ⟨K,L,h,hv⟩
    obtain ⟨a,w,r⟩ := (exact_team hp hc together_valid B).mp ⟨K,L,box_decodes h,hv⟩
    exact ⟨a,(add_iff c a).mpr w,r⟩
  · rintro ⟨a,w,r⟩
    exact ⟨_,_,from_add hp w,(coord_volume hp a).trans r⟩

theorem split_exact (hp : p.Prime) (hc : ∀ d, c d ≤ m) (B : ℕ) :
    (∃ K : I → Obs p m V, ∃ L : Obs p m (I → V),
      Split K L (tensor c) ∧ volume K L ≤ B) ↔
    ∃ a, PowerCover c a ∧ p^(cost a) ≤ B := by
  constructor
  · rintro ⟨K,L,h,hv⟩
    obtain ⟨a,w,r⟩ := (exact_team hp hc apart_valid B).mp ⟨K,L,split_decodes h,hv⟩
    exact ⟨a,(power_iff c a).mpr w,r⟩
  · rintro ⟨a,w,r⟩
    exact ⟨_,_,from_power hp w,(coord_volume hp a).trans r⟩

end
end PricedCover
