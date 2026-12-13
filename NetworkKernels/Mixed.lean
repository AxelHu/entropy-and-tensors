import NetworkKernels.Representation
import NetworkKernels.Encoder
import Mathlib.Algebra.Field.ZMod

/-! # Mixed-linear local maps and independent source tuples -/
namespace NetworkKernels
open Subgroup
universe u v
variable {G : Type u} [Group G] {ι : Type} [Fintype ι] {L : ι → Layer G}
variable {J : Type v}

noncomputable abbrev Layer.output (D : Layer G) (N : Subgroup G) :=
  D.V ⧸ D.kernel N

noncomputable def Layer.read (D : Layer G) (N : Subgroup G) : D.V →ₗ[ZMod D.p] D.output N :=
  (D.kernel N).mkQ

lemma Layer.size_eq (D : Layer G) (N : Subgroup G) :
    D.size N = Nat.card (D.output N) := (D.kernel N).toAddSubgroup.index_eq_card

/-- A local encoder is defined on every input tuple, not just on those
realizable by a network word. -/
theorem Representation.encoder (h : Representation.{u,v} G ι L) (i : ι)
    (B : J → Subgroup G) (T : Subgroup G) (hd : (⨅ j, B j) ≤ T) :
    ∃ f : (∀ j, (L i).output (B j)) →ₗ[ZMod (L i).p] (L i).output T,
      ∀ x : (L i).V, f (fun j => (L i).read (B j) x) = (L i).read T x := by
  haveI : Fact (L i).p.Prime := ⟨(L i).prime⟩
  exact local_encoder (K := ZMod (L i).p) (V := (L i).V) (fun j => (L i).kernel (B j))
    ((L i).kernel T) (h.dependency i T B hd)

theorem Representation.source [Fintype J] (h : Representation.{u,v} G ι L)
    (B : J → Subgroup G) (hn : ∀ j, (B j).Normal) (hb : Basis B) :
    (∀ i, Function.Bijective (fun (x : (L i).V) j => (L i).read (B j) x)) ∧
    ∀ j, Nat.card (∀ i, (L i).output (B j)) = (B j).index := by
  obtain ⟨hr,hc⟩ := h.bases B hn hb
  constructor
  · intro i
    haveI : Fact (L i).p.Prime := ⟨(L i).prime⟩
    exact source_bijection (K := ZMod (L i).p) (V := (L i).V) (fun j => (L i).kernel (B j))
      (hr i).1 (hr i).2
  · intro j
    rw [Nat.card_pi]
    simpa only [Layer.size_eq] using hc j

theorem Representation.joint (h : Representation.{u,v} G ι L)
    (B : J → Subgroup G) (hn : ∀ j, (B j).Normal) :
    (∏ i, (⨅ j, (L i).kernel (B j)).toAddSubgroup.index) ∣ (⨅ j, B j).index := by
  simp_rw [← h.meet]
  exact h.size _ (normal_iInf_normal hn)

end NetworkKernels
