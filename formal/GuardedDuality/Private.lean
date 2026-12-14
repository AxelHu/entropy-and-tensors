import GuardedDuality.Protocol

/-! # Two maximal coalitions covering the private tests on a strip -/

namespace GuardedDuality.Channel.Panel
open scoped Classical
noncomputable section
open Role
variable {M I Ω K : Type} [Field K] {a : Panel M I Ω K} {S : Set a.Role}

def safe (a : Panel M I Ω K) (i : I) (c : Option (Fin (a.len i))) : Set a.Role
  | data m => m ∈ a.must i ∨ (c = none ∧ m ∈ a.can i)
  | label t => t = i
  | axis b => b = some i
  | unlock _ => False
  | Role.guard t => t = i
  | plain t j => t = i ∧ ∀ n, c = some n → j.val < n.val
  | twist t j => t = i ∧ ∃ n, c = some n ∧ j.val = n.val

@[simp] lemma safe_data {i : I} {c} {m : M} :
    data m ∈ a.safe i c ↔ m ∈ a.must i ∨ (c = none ∧ m ∈ a.can i) := Iff.rfl

@[simp] lemma safe_label {i t : I} {c} : label t ∈ a.safe i c ↔ t = i := Iff.rfl

@[simp] lemma safe_axis {i : I} {c b} : axis b ∈ a.safe i c ↔ b = some i := Iff.rfl

@[simp] lemma safe_unlock {i t : I} {c} : unlock t ∉ a.safe i c :=
  fun h => h

@[simp] lemma safe_guard {i t : I} {c} : Role.guard t ∈ a.safe i c ↔ t = i := Iff.rfl

@[simp] lemma safe_plain {i t : I} {c j} : plain t j ∈ a.safe i c ↔
    t = i ∧ ∀ n, c = some n → j.val < n.val := Iff.rfl

@[simp] lemma safe_twist {i t : I} {c j} : twist t j ∈ a.safe i c ↔
    t = i ∧ ∃ n, c = some n ∧ j.val = n.val := Iff.rfl

lemma safe_quiet (a : Panel M I Ω K) (i : I) (c : Option (Fin (a.len i))) :
    Quiet (a.safe i c) := by
  constructor
  · have unique (b) (hb : b ∈ axisSet (a.safe i c)) : b = some i := by
      rcases hb with t|⟨s,rfl,t|⟨j,t⟩|⟨j,t⟩⟩
      · exact t
      · rw [safe_label.mp t]
      · rw [(safe_plain.mp t).1]
      · rw [(safe_twist.mp t).1]
    exact fun _ h _ e => (unique _ h).trans (unique _ e).symm
  · rw [Set.disjoint_left]
    intro t hl hr
    have eq : t = i := by
      rcases hr with g|⟨j,h⟩
      · exact g
      · exact (safe_twist.mp h).1
    subst t
    rcases hl with h|⟨m,s,w,z⟩
    · exact safe_unlock h
    · exact z (((safe_data.mp s).resolve_left w).2)
  · rintro t _ _ ⟨j,tj,rfl⟩
    obtain ⟨rfl,n,rfl,e⟩ := safe_twist.mp tj
    constructor
    · rintro (⟨r,hr,l⟩|⟨r,hr,l⟩)
      · exact Nat.not_lt_of_le (e ▸ l) ((safe_plain.mp hr).2 n rfl)
      obtain ⟨_,k,w,eq⟩ := safe_twist.mp hr
      rw [← Option.some.inj w] at eq
      omega
    · intro m hm t
      rcases safe_data.mp t with s|⟨h,_⟩
      · exact a.apart _ _ s hm
      · cases h

lemma no_twist_of_no_label (s : (axisSet S).Subsingleton)
    (b : Disjoint (leftSet S) (rightSet S)) (u : ∀ i, label i ∉ S) :
    Quiet S := ⟨s,b,fun i r => (u i r.1).elim⟩

lemma axisSpec {b} : b ∈ axisSet S ↔
    axis b ∈ S ∨ ∃ i, some i = b ∧ (label i ∈ S ∨
      (∃ j, plain i j ∈ S) ∨ (∃ j, twist i j ∈ S)) := Iff.rfl

lemma rightSpec {i} : i ∈ rightSet S ↔ Role.guard i ∈ S ∨ ∃ j, twist i j ∈ S := Iff.rfl

lemma spare (a : Panel M I Ω K) (i : I) : Quiet ({axis (some i),unlock i} : Set a.Role) := by
  apply no_twist_of_no_label
  · simp [Set.Subsingleton,axisSpec]
  · simp [Set.disjoint_left,rightSpec]
  · simp

lemma solo (a : Panel M I Ω K) [Nonempty Ω] [Nonempty I] (x : a.Role) :
    Hides a.offer {x} := by
  cases x with
  | label i => exact (a.safe_quiet i none).hides.less (by simp)
  | plain i j => exact (a.safe_quiet i none).hides.less (by simp)
  | twist i j => exact (a.safe_quiet i (some j)).hides.less (by simp)
  | guard i => exact (a.safe_quiet i none).hides.less (by simp)
  | unlock i => exact (a.spare i).hides.less (by simp)
  | data m =>
    apply Quiet.hides
    apply no_twist_of_no_label
    · simp [Set.Subsingleton,axisSpec]
    · simp [Set.disjoint_left,rightSpec]
    · simp
  | axis b =>
    apply Quiet.hides
    apply no_twist_of_no_label
    · simp [Set.Subsingleton,axisSpec]
    · simp [Set.disjoint_left,rightSpec]
    · simp

end
end GuardedDuality.Channel.Panel
