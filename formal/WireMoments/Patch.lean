import WireMoments.Stencil
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.Fintype.EquivFin

/-! Patching disjoint cycles, retaining an orbit transversal. -/
namespace WireMoments
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

def Runs (P : Equiv.Perm I) (L : List I) :=
  ∀ i (h : i+1<L.length), P L[i]=L[i+1]

def Agrees (P : Equiv.Perm I) (L : List I) := ∀ x ∈ L, P x=L.formPerm x

omit [Fintype I] in
theorem reach_one (P : Equiv.Perm I) {L : List I} (h : Agrees P L) (d : L.Nodup)
    {x : I} (hx : x∈L) (u : L≠[]) :
    ∃ k, (P^[k]) x = L.head u := by
  have same (n : ℕ) (v : I) (hv : v∈L) : (P^[n]) v = (L.formPerm^[n]) v := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h _ hv]
      exact ih _ (List.formPerm_apply_mem_of_mem hv)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  use L.length-i
  rw [same _ _ (List.getElem_mem hi),Equiv.Perm.iterate_eq_pow,
    List.formPerm_pow_apply_getElem L d _ i hi,List.head_eq_getElem]
  congr 1
  rw [Nat.add_sub_of_le (by omega : i≤L.length),Nat.mod_self]

theorem pack (L : Fin m → List I) (d : ∀ i, (L i).Nodup)
    (ok : ∀ i, L i ≠ []) (all : ∀ x, ∃ i, x∈L i)
    (unique : ∀ i j x, x∈L i → x∈L j → i=j) :
    ∃ (P : Equiv.Perm I) (b : Fin m → I), Hits P b ∧ ∀ i, Agrees P (L i) := by
  choose c hc using all
  let f (x : I) := (L (c x)).formPerm x
  have useL (i : Fin m) (x : I) (hx : x∈L i) : f x=(L i).formPerm x := by
    unfold f
    rw [unique _ _ x (hc x) hx]
  have inj : Function.Injective f := by
    intro x y e
    have sh : c x=c y := by
      apply unique _ _ (f x)
      · exact List.formPerm_apply_mem_of_mem (hc x)
      · rw [e]
        exact List.formPerm_apply_mem_of_mem (hc y)
    exact (L (c y)).formPerm.injective (by
      rwa [← useL _ y (hc y),← useL _ x (by rw [← sh]; exact hc x)])
  let P := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  refine ⟨P, fun i => (L i).head (ok i),?_,useL⟩
  intro x
  obtain ⟨k,hk⟩ := reach_one P (L:=L (c x)) (useL _) (d _) (hc x) (ok _)
  exact ⟨k,c x,hk⟩

end WireMoments
