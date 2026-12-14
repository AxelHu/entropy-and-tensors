import PolynomialSpectrum.Difference

/-! Finite polynomial data recur along every idempotent ultrafilter. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

lemma fixed {α B : Type*} [Finite B] (u : Ultrafilter α) (f : α → B) :
    ∃ b, ∀ᶠ x in u, f x = b := by
  by_contra! h
  have hc : ∀ᶠ x in u, ∀ b ∈ (univ : Set B), f x ≠ b :=
    (eventually_all_finite finite_univ).mpr fun b _ =>
      h b
  obtain ⟨x,hx⟩ := hc.exists
  exact hx (f x) (mem_univ _) rfl

variable {G A : Type} [AddCommGroup G] [AddCommGroup A] [Finite A]

lemma thick_idempotent {S : Set G}
    (hS : ∀ F : Finset G, ∃ b, ∀ x ∈ F, x + b ∈ S) :
    ∃ u : Ultrafilter G, u + u = u ∧ ∀ᶠ x in u, x ∈ S := by
  let T : Finset G → Set (Ultrafilter G) := fun F =>
    ⋂ x ∈ F, {u | ∀ᶠ y in u, x + y ∈ S}
  have ht (F : Finset G) (u : Ultrafilter G) :
      u ∈ T F ↔ ∀ x ∈ F, ∀ᶠ y in u, x + y ∈ S := by simp [T]
  have hc (F : Finset G) : IsClosed (T F) :=
    isClosed_iInter fun _ => isClosed_iInter fun _ => ultrafilter_isClosed_basic _
  have hd : Directed (· ⊇ ·) T := by
    intro F F'
    refine ⟨F ∪ F', fun u hu => (ht F u).mpr fun x hx => ?_,
      fun u hu => (ht F' u).mpr fun x hx => ?_⟩
    · exact (ht _ u).mp hu x (Finset.mem_union_left _ hx)
    exact (ht _ u).mp hu x (Finset.mem_union_right _ hx)
  have hp (F : Finset G) : (T F).Nonempty := by
    obtain ⟨b,hb⟩ := hS F
    exact ⟨pure b,(ht F _).mpr fun x hx => mem_pure.mpr (hb x hx)⟩
  have he := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hp (fun F => (hc F).isCompact) hc
  have ha (u v : Ultrafilter G) (hv : v ∈ ⋂ F, T F) : u + v ∈ ⋂ F, T F := by
    refine mem_iInter.mpr fun F => (ht _ _).mpr fun x _ => ?_
    rw [Ultrafilter.eventually_add]
    apply Eventually.of_forall
    intro y
    filter_upwards [(ht _ v).mp (mem_iInter.mp hv {x+y}) (x+y) (by simp)] with z hz
    rwa [←add_assoc]
  obtain ⟨u,hu,idm⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left _ he (isClosed_iInter hc).isCompact
    (fun u _ v hv => ha u v hv)
  exact ⟨u,idm,by simpa using (ht _ u).mp (mem_iInter.mp hu {0}) 0 (by simp)⟩

lemma Poly.recur {d : ℕ} {f : G → A} (hf : Poly d f)
    {u : Ultrafilter G} (hu : u+u = u) : ∀ᶠ x in u, f x = f 0 := by
  induction d generalizing f with
  | zero => rw [Poly] at hf; exact Eventually.of_forall fun x => hf x 0
  | succ d ih =>
    obtain ⟨c,hc⟩ := fixed u f
    have hv : ∀ᶠ x in u, ∀ᶠ y in u, f (x+y) = c := by
      rw [←Ultrafilter.eventually_add u u (fun x => f x = c),hu]
      exact hc
    filter_upwards [hv] with x hx
    obtain ⟨y,hy,hy',he⟩ :=
      (hx.and (hc.and (ih (poly_succ.mp hf x)))).exists
    rw [diff,diff,add_comm y,hy,hy',sub_self,zero_add] at he
    exact sub_eq_zero.mp he.symm

end PolynomialSpectrum
