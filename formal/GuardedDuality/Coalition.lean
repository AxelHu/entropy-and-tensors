import GuardedDuality.Panel

/-! # Which observations are present in a coalition? -/

namespace GuardedDuality.Channel.Panel
open scoped Classical
noncomputable section
open Role
variable {M I Ω K : Type} [Field K] {a : Panel M I Ω K} {S : Set a.Role}

def axisSet (S : Set a.Role) : Set (Option I) := fun b =>
  axis b ∈ S ∨ ∃ i, some i = b ∧ (label i ∈ S ∨
    (∃ j, plain i j ∈ S) ∨ (∃ j, twist i j ∈ S))

def leftSet (S : Set a.Role) : Set I := fun i =>
  unlock i ∈ S ∨ ∃ m, data m ∈ S ∧ m ∉ a.must i ∧ m ∉ a.can i

def rightSet (S : Set a.Role) : Set I := fun i =>
  Role.guard i ∈ S ∨ ∃ j, twist i j ∈ S

def shown (S : Set a.Role) : Set (I × Option M)
  | (i,none) => label i ∈ S
  | (i,some m) => data m ∈ S ∧ m ∈ a.must i

def exposed (S : Set a.Role) (i : I) : Set ℕ := fun n =>
  (∃ j, plain i j ∈ S ∧ n ≤ j.val) ∨ ∃ j, twist i j ∈ S ∧ n < j.val

def twisted (S : Set a.Role) (i : I) : Set ℕ := fun n =>
  ∃ j, twist i j ∈ S ∧ n = j.val

def observations (S : Set a.Role) (x y : Ω) : Prop :=
  (∀ m, data m ∈ S → a.see m x y) ∧ ∀ i, label i ∈ S → a.tag i x y

def revealed (S : Set a.Role) (i : I) : Prop :=
  label i ∈ S ∧ ∀ m ∈ a.must i, data m ∈ S

lemma masksVisible (i : I) : ↑(a.keys i) ⊆ shown S ↔ revealed S i := by
  refine ⟨fun h => ⟨h (Finset.mem_insert_self ..),fun m hm =>
    (show data m ∈ S ∧ m ∈ a.must i from h (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hm))).1⟩,?_⟩
  intro h j hj
  rcases Finset.mem_insert.mp hj with rfl|t
  · exact h.1
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp t
  exact ⟨h.2 m hm,hm⟩

variable {x y : State M I Ω K}

lemma axis_agree (h : Agree a.offer S x y) {b : Option I} (hb : b ∈ axisSet S) :
    a.axisValue b x = a.axisValue b y := by
  rcases hb with t | ⟨i,rfl,t|⟨j,t⟩|⟨j,t⟩⟩
  · exact h _ t
  · exact (h _ t).2
  · exact (h _ t).1
  · exact (h _ t).1.1.1

lemma right_agree (h : Agree a.offer S x y) {i : I} (hi : i ∈ rightSet S) :
    shield i x = shield i y := by
  rcases hi with t | ⟨j,t⟩
  · exact h _ t
  · exact (h _ t).1.1.2

lemma left_agree (h : Agree a.offer S x y) {i : I} (hi : i ∈ leftSet S) :
    x.2.2.2.1 i = y.2.2.2.1 i := by
  rcases hi with t | ⟨m,t,w,z⟩
  · exact h _ t
  have g : a.addenda m x = a.addenda m y := (h _ t).2
  simpa [addenda,w,z] using congrFun g i

lemma mask_agree (h : Agree a.offer S x y) {b} (hb : b ∈ shown S) :
    x.2.2.2.2 b = y.2.2.2.2 b := by
  rcases b with ⟨i,_|m⟩
  · exact (h (label i) hb).1.2
  change data m ∈ S ∧ m ∈ a.must i at hb
  have g : a.addenda m x = a.addenda m y := (h _ hb.1).2
  simpa [addenda,hb.2] using congrFun g i

lemma digit_agree (h : Agree a.offer S x y) {i n} (hn : n ∈ exposed S i) :
    a.digits i x.2.1 n = a.digits i y.2.1 n := by
  rcases hn with ⟨j,t,w⟩ | ⟨j,t,w⟩
  · have g : a.segment i (j.val+1) x = a.segment i (j.val+1) y := (h _ t).2
    exact congrFun g ⟨n,Nat.lt_succ_of_le w⟩
  · have g : a.segment i j.val x = a.segment i j.val y := (h _ t).1.2
    exact congrFun g ⟨n,w⟩

lemma raw_agree (h : Agree a.offer S x y) : observations S x.2.1 y.2.1 :=
  ⟨fun _ t => (h _ t).1,fun _ t => (h _ t).1.1⟩

lemma encrypted_agree (h : Agree a.offer S x y) {i n} (hn : n ∈ twisted S i)
    (v : revealed S i) (e : a.digits i x.2.1 n = a.digits i y.2.1 n) :
    x.1 = y.1 := by
  obtain ⟨j,t,rfl⟩ := hn
  have c : a.encrypted i j.val x = a.encrypted i j.val y := (h _ t).2
  have m : ∑ b ∈ a.keys i, x.2.2.2.2 b = ∑ b ∈ a.keys i, y.2.2.2.2 b :=
    Finset.sum_congr rfl fun _ w => mask_agree h ((masksVisible i).mpr v w)
  rw [encrypted,encrypted,m,e] at c
  exact add_right_cancel (add_right_cancel c)

end
end GuardedDuality.Channel.Panel
