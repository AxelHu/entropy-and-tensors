import ReplicaBounds.Shrink
import ReplicaBounds.Pauli
import Mathlib.Data.Set.Card

/-!
Inclusion-minimal support with a distinguished nonzero coordinate.
For the four-element alphabet, it offers either a local line at
every site (possibly in a smaller cut), or a full transport.
-/
namespace ReplicaBounds
open Pauli
variable {I L : Type*} [AddCommGroup L]
variable (π : I → L →+ Axis)

def active (S : Set I) (i : I) (x : L) :=
  onSet π S x ∧ π i x ≠ 0

def shortest (S : Set I) (i : I) :=
  ∀ x, active π S i x → ∀ k ∈ S, π k x ≠ 0

theorem reduce [Finite I] {S : Set I} {i : I} {u : L} (h : active π S i u) :
    ∃ R ⊆ S, ∃ v, active π R i v ∧ shortest π R i := by
  classical
  let P (n : ℕ) := ∃ R ⊆ S, ∃ v, active π R i v ∧ R.ncard = n
  have yes : ∃ n, P n := ⟨_, S,Set.Subset.rfl,u,h,rfl⟩
  obtain ⟨R,sub,v,b,e⟩ := Nat.find_spec yes
  refine ⟨R,sub,v,b,fun z hz j hj jz => ?_⟩
  let T := R \ {j}
  have mem : onSet π T z := by
    intro k hk
    by_cases h : k=j
    · exact h.symm ▸ jz
    · exact hz.1 k (fun m => hk ⟨m,h⟩)
  have lt := Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset
    (show T ⊆ R from Set.diff_subset)).mpr ⟨j,hj,fun m => m.2 rfl⟩)
  have ge := Nat.find_min' yes (m := T.ncard)
    ⟨T,Set.diff_subset.trans sub,z,⟨mem,hz.2⟩,rfl⟩
  omega

def carries (S : Set I) :=
  (∃ f : Axis → L, f 0=0 ∧ (∀ x, onSet π S (f x)) ∧
    ∀ k ∈ S, Function.Bijective (fun x => π k (f x))) ∧
  (∀ z, onSet π S z → ∀ j ∈ S, π j z = 0 → ∀ k ∈ S, π k z = 0)

theorem full_line {S : Set I} {i : I} (h : shortest π S i)
    (u v : L) (hu : active π S i u) (hv : active π S i v)
    (ne : π i v ≠ π i u) : carries π S := by
  classical
  have all (a : Axis) : ∃ x, onSet π S x ∧ π i x = a := by
    have cases : ∀ b c a : Axis, b ≠ 0 → c ≠ 0 → c ≠ b →
        a=0 ∨ a=b ∨ a=c ∨ a=c-b := by decide
    rcases cases _ _ a hu.2 hv.2 ne with e|e|e|e
    · exact ⟨0,fun _ _ => map_zero _,by rw [e,map_zero]⟩
    · exact ⟨u,hu.1,e.symm⟩
    · exact ⟨v,hv.1,e.symm⟩
    · exact ⟨v-u,sub_on π hv.1 hu.1,by rw [map_sub,e]⟩
  let f (a : Axis) := if a=0 then (0:L) else (all a).choose
  have zero : f 0=0 := if_pos rfl
  have p (a) : onSet π S (f a) ∧ π i (f a)=a := by
    by_cases ha : a=0
    · subst a; rw [zero]; exact ⟨fun _ _ => map_zero _,map_zero _⟩
    · rw [show f a = (all a).choose from if_neg ha]; exact (all a).choose_spec
  have factor (x y) (hx : onSet π S x) (hy : onSet π S y)
      (k) (hk : k∈S) (e : π k x = π k y) : π i x = π i y := by
    by_contra bad
    have act : active π S i (x-y) :=
      ⟨sub_on π hx hy,by rw [map_sub]; exact sub_ne_zero.mpr bad⟩
    exact h _ act k hk (by rw [map_sub,e,sub_self])
  have bij (k) (hk : k∈S) : Function.Bijective (fun a => π k (f a)) := by
    have inj : Function.Injective (fun a => π k (f a)) := by
      intro x y e
      simpa only [(p x).2,(p y).2] using factor _ _ (p x).1 (p y).1 k hk e
    exact ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨⟨f,zero,fun x => (p x).1,bij⟩,fun z hz j hj e k hk => ?_⟩
  obtain ⟨x,hx⟩ := (bij k hk).2 (π k z)
  change π k (f x) = π k z at hx
  have fz := factor _ _ hz (p 0).1 j hj (by rw [zero,e,map_zero])
  have fx := factor _ _ (p x).1 hz k hk hx
  rw [fz,(p 0).2,(p x).2] at fx
  rw [← hx,fx,zero,map_zero]

private theorem remaining : ∀ r s t : Axis, r ≠ 0 → s ≠ 0 → s ≠ r →
    t ≠ r → t-s ≠ r → t=0 ∨ t=s := by
  intro r s t a b c d e
  have cases : ∀ b c a : Axis, b ≠ 0 → c ≠ 0 → c ≠ b →
        a=0 ∨ a=b ∨ a=c ∨ a=c-b := by decide
  rcases cases r s t a b c with f|f|f|f
  · exact Or.inl f
  · exact (d f).elim
  · exact Or.inr f
  · exfalso; apply e
    rw [f,sub_right_comm,sub_self,zero_sub]
    exact (by decide : ∀ x : Axis, -x=x) r

theorem axes {R : Set I} {j : I} {u : L} (a : anchor π R j u)
    (h : shortest π R j) (k) (hk : k ∈ R) :
    ∃ R' ⊆ R, ∃ v, anchor π R' k v := by
  classical
  have pu := h u ⟨a.1,a.2.1⟩ k hk
  by_cases d : ∀ z, onSet π R z → π k z = 0 ∨ π k z = π k u
  · exact ⟨R,Set.Subset.rfl,u,a.1,pu,d⟩
  push Not at d
  obtain ⟨z,hz,nz,ne⟩ := d
  have ex : ∃ v, onSet π R v ∧ π j v = 0 ∧ π k v ≠ 0 := by
    rcases a.2.2 z hz with e|e
    · exact ⟨z,hz,e,nz⟩
    · exact ⟨z-u,sub_on π hz a.1,by rw [map_sub,e,sub_self],
        by rw [map_sub]; exact sub_ne_zero.mpr ne⟩
  obtain ⟨v,hv,vj,vk⟩ := ex
  have avoid (x) (hx : onSet π R x) (e : π j x=0) : π k x ≠ π k u := by
    intro r
    have m : active π R j (u-x) := ⟨sub_on π a.1 hx,by rw [map_sub,e,sub_zero]; exact a.2.1⟩
    exact h _ m k hk (by rw [map_sub,r,sub_self])
  refine ⟨R \ {j},Set.diff_subset,v,?_,vk,fun x hx => ?_⟩
  · intro l hl
    by_cases e : l=j
    · subst l; exact vj
    · exact hv l (fun m => hl ⟨m,e⟩)
  · have hx' : onSet π R x := fun l hl => hx l (fun b => hl b.1)
    have xj : π j x = 0 := hx _ (by simp)
    have dist := avoid _ (sub_on π hx' hv) (by rw [map_sub,xj,vj,sub_zero])
    rw [map_sub] at dist
    exact remaining _ _ _ pu vk (avoid _ hv vj) (avoid _ hx' xj) dist

end ReplicaBounds
