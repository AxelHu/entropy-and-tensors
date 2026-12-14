import ReplicaBounds.Spread

/-!
The projection to the unanchored positions is a direct code
projection. On a physically connected component all sites have
direct anchors, or none do. Applies to any additive four-letter code.
-/
namespace ReplicaBounds
open Pauli
variable {I L : Type*} [Finite I] [AddCommGroup L]
variable (π : I → L →+ Axis)

def projects (A : Set I) (x : L) :=
  ∃ y, (∀ i∈A, π i y = 0) ∧ ∀ i, i ∉ A → π i y = π i x

def atomic :=
  ∀ A : Set I, (∀ x, projects π A x) → A=∅ ∨ A=Set.univ

theorem projection : ∀ x, projects π {i | anchored π Set.univ i} x := by
  classical
  let A := {i | anchored π Set.univ i}
  let P (n : ℕ) := ∃ S : Set I, ∃ x, onSet π S x ∧ ¬ projects π A x ∧ S.ncard=n
  by_contra! bad
  obtain ⟨x,hx⟩ := bad
  have yes : ∃ n, P n := ⟨_,Set.univ,x,fun _ h => (h trivial).elim,hx,rfl⟩
  obtain ⟨S,z,hz,no,e⟩ := Nat.find_spec yes
  have need : ∃ i, i∉A ∧ π i z ≠ 0 := by
    by_contra! h
    exact no ⟨0,fun _ _ => map_zero _,fun k hk => by rw [h k hk,map_zero]⟩
  obtain ⟨i,hi,p⟩ := need
  have mem : i∈S := by by_contra h; exact p (hz _ h)
  obtain ⟨R,sub,u,r,sh⟩ := reduce π (show active π S i z from ⟨hz,p⟩)
  have ir : i∈R := by by_contra h; exact r.2 (r.1 i h)
  have q : ¬ (∀ v, onSet π R v → π i v = 0 ∨ π i v = π i u) :=
    fun m => hi ⟨R,Set.subset_univ _,u,r.1,r.2,m⟩
  push Not at q
  obtain ⟨v,hv,pv,ne⟩ := q
  have t := full_line π sh u v r ⟨hv,pv⟩ ne
  have miss (j) (h : j∈A) : j ∉ R := by
    obtain ⟨T,inc,w,a⟩ := h
    exact fun jr => hi (spread π ir jr inc (Set.subset_univ _) a t)
  obtain ⟨f,_,fs,bij⟩ := t.1
  obtain ⟨a,ha⟩ := (bij i ir).2 (π i z)
  change π i (f a) = π i z at ha
  have onCut : onSet π (S \ {i}) (z - f a) := by
    intro k hk
    by_cases h : k=i
    · subst k; rw [map_sub,ha,sub_self]
    · have ks : k∉S := fun m => hk ⟨m,h⟩
      rw [map_sub,hz _ ks,fs _ _ (fun m => ks (sub m)),sub_zero]
  have simpler : projects π A (z-f a) := by
    by_contra bad
    have ge := Nat.find_min' yes (m := (S \ {i}).ncard) ⟨_,_,onCut,bad,rfl⟩
    have lt := Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset
      (show S \ {i} ⊆ S from Set.diff_subset)).mpr ⟨i,mem,fun m => m.2 rfl⟩)
    omega
  obtain ⟨y,cy,dy⟩ := simpler
  exact no ⟨y + f a,fun k hk => by rw [map_add,cy k hk,fs _ _ (miss k hk),add_zero],
    fun k hk => by rw [map_add,dy k hk,map_sub,sub_add_cancel]⟩

theorem dichotomy (h : atomic π) :
    (∀ i, anchored π Set.univ i) ∨ (∀ i, ¬ anchored π Set.univ i) := by
  rcases h _ (projection π) with none|all
  · right; intro i hi
    have t : i ∈ {k | anchored π Set.univ k} := hi
    rw [none] at t; exact t
  · left; intro i
    change i ∈ {k | anchored π Set.univ k}
    rw [all]; trivial

end ReplicaBounds
