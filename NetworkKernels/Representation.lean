import NetworkKernels.Linear
import Mathlib.Algebra.Module.Submodule.Lattice

/-! # A simultaneous prime-field representation with cost divisibility -/
namespace NetworkKernels
open Subgroup
universe u v
variable {G : Type u} [Group G] {J : Type v}

def Layer.Basis (L : Layer G) [Fintype J] (B : J → Subgroup G) : Prop :=
  (⨅ j, L.kernel (B j)) = ⊥ ∧ (∏ j, L.size (B j)) = Nat.card L.V

lemma Compatible.meet {S : Subgroup G} {L : Layer G} (h : Compatible S L)
    (B : J → Subgroup G) : L.kernel (⨅ j, B j) = ⨅ j, L.kernel (B j) := by
  obtain ⟨e,he⟩ := h.2.2
  simp_rw [he, restrict_meet, e.map_iInf]

lemma Compatible.dependency {S : Subgroup G} {L : Layer G} (h : Compatible S L)
    (N : Subgroup G) (B : J → Subgroup G) (hb : (⨅ j, B j) ≤ N) :
    (⨅ j, L.kernel (B j)) ≤ L.kernel N := by
  rw [← h.meet]
  obtain ⟨e,he⟩ := h.2.2
  rw [he, he]
  exact e.monotone fun _ hx => hb hx

lemma Compatible.basis [Fintype J] {S : Subgroup G} {L : Layer G}
    (h : Compatible S L) (B : J → Subgroup G)
    (hb : Basis (fun j => (B j).subgroupOf S)) : L.Basis B := by
  obtain ⟨e,he⟩ := h.2.2
  constructor
  · simp_rw [he, ← e.map_iInf, hb.1,e.map_bot]
  · simp_rw [h.2.1,h.1]
    exact hb.2

structure Representation (G : Type u) [Group G] (ι : Type) [Fintype ι]
    (L : ι → Layer G) : Prop where
  volume : (∏ i, Nat.card (L i).V) = Nat.card G
  meet : ∀ (i : ι) {J : Type v} (B : J → Subgroup G),
    (L i).kernel (⨅ j, B j) = ⨅ j, (L i).kernel (B j)
  dependency : ∀ (i : ι) (N : Subgroup G) {J : Type v} (B : J → Subgroup G),
    (⨅ j, B j) ≤ N → (⨅ j, (L i).kernel (B j)) ≤ (L i).kernel N
  size : ∀ N : Subgroup G, N.Normal → (∏ i, (L i).size N) ∣ N.index
  bases : ∀ {J : Type v} [Fintype J] (B : J → Subgroup G),
    (∀ j, (B j).Normal) → Basis B →
    (∀ i, (L i).Basis B) ∧ ∀ j, (∏ i, (L i).size (B j)) = (B j).index

/-- The same family preserves every functional dependency, and every
independent determining system of normal quotient symbols. -/
theorem represent (G : Type u) [Group G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Layer G), Representation.{u,v} G ι L := by
  classical
  obtain ⟨ι,fi,A,he,ha⟩ := elementary_cover G
  have h (i : ι) : ∃ L : Layer G, Compatible (A i) L := by
    obtain ⟨p,hp,hb⟩ := he i
    exact to_layer _ hp hb
  choose L hL using h
  refine ⟨ι,fi,L,?_,fun i _ B => (hL i).meet B,fun i N _ B => (hL i).dependency N B,?_,?_⟩
  · simpa only [fun i => (hL i).1] using ha.size
  · intro N hn
    simpa only [fun i => (hL i).2.1, cost] using ha.cost_dvd N hn
  intro J fj B hn hb
  obtain ⟨hr,hc⟩ := ha.preserve B hn hb
  refine ⟨fun i => (hL i).basis B (hr i), fun j => ?_⟩
  simpa only [fun i => (hL i).2.1, cost] using hc j

end NetworkKernels
