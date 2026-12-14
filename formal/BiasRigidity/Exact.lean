import BiasSpectrum.FiniteList

/-! The recoding in BiasSpectrum gives not just equality of output
laws, but equality at every input, on the original free input spaces.
We retain that part of the argument throughout the finite list. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

open BiasSpectrum.Model
variable {κ A : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

def Same {M : Model κ A N} (L : Model κ A N) {n : κ → ℕ} (F : M.Atoms n) :=
  ∃ G : L.Atoms n, L.tested G ∧
    (fun x => L.P (assemble G x)) = (fun x => M.P (assemble F x))

def ExactStep (M : Model κ A N) : Prop :=
  ∀ (s : Slot κ), 2 ≤ s.val.card → ∀ ψ : AddChar (M.H s).obj ℂ, ψ ≠ 0 →
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset (Model κ A N),
      (∀ L ∈ S, M.Smaller L) ∧
      ∀ (n : κ → ℕ) (F : M.Atoms n), M.tested F → ε ≤ bias ψ (F s) →
        ∃ L ∈ S, Same L F

variable {V : Type} [AddCommGroup V] [Fintype V] {M : Model κ A N}
  {s : Slot κ} {n : κ → ℕ} {F : M.Atoms n} {D : Tags N n V}
  {G : (Slot κ → V) → (M.H s).obj}

lemma pointwise_recode (hf : Realizes F) (hd : Realizes (H:=fun _ => V) D)
    (hg : Respect (J:=fun _ => V) s G) (hs : 2 ≤ s.val.card)
    (L : AddSubgroup (M.H s).obj) (hz : ∀ t, s.val.card ≤ t.val.card → ∀ x, D t x = 0)
    (hl : ∀ x, F s x - G (assemble (H:=fun _ => V) D x) ∈ L)
    (hv : ∀ v : V, N • v = 0) (hL : primeLength (Fintype.card L) < M.cost s) :
    ∃ E : M.Environment V, M.Smaller (enlarged E hv hg) ∧
        Same (enlarged E hv hg) F := by
  obtain ⟨E,he,ht,hmem,hon⟩ := envelopes hf hd hg hs L hz hl
  let M' := enlarged E hv hg
  let F' : M'.Atoms n := fun t x => ⟨raw F D G t x,hmem t x⟩
  have hf' : Realizes F' := by
    intro t
    have hh := raw_atom hf hd hg t
    exact ⟨fun i hi x y z => Subtype.ext (hh.1 _ hi x y z),
      fun i hi x y => Subtype.ext (hh.2 _ hi x y)⟩
  refine ⟨E,⟨reduced_cost E hv hg hs L hL he ht,reduced_faithful E hv hg L he ht⟩,
    F',⟨hf',?_⟩,?_⟩
  · intro t h₁
    apply (hf' t).test_image h₁
    intro a
    obtain ⟨x,hx⟩ := hon t h₁ a.val a.property
    exact ⟨x,Subtype.ext hx⟩
  · have e : (fun x => M'.P (assemble F' x)) = (fun x => M.P (assemble F x)) := by
      funext x
      change M.P (recombine E G (assemble F' x)) = _
      congr 1
      funext t
      exact sub_add_cancel (F t x)
        ((Pi.single s (G (assemble (H:=fun _ => V) D x)) : ∀ u, (M.H u).obj) t)
    exact e

theorem exact_step (hi : M.LocalInverse) : ExactStep M := by
  intro s hs ψ hψ ε hε
  obtain ⟨V,hV⟩ := hi s hs ψ hψ ε hε
  let Q := M.Environment V.obj ×
    {G : (Slot κ → V.obj) → (M.H s).obj // Respect (J:=fun _ => V.obj) s G}
  let out : Q → Model κ A N := fun p => enlarged p.1 V.ann p.2.property
  haveI : Finite Q := by unfold Q Environment;infer_instance
  letI := Fintype.ofFinite Q
  let S := (Finset.univ.image out).filter M.Smaller
  refine ⟨S,fun L hL => (Finset.mem_filter.mp hL).2,?_⟩
  intro n F hf hb
  obtain ⟨L,D,G,hL,hd,hg,hz,h⟩ := hV n F hf hb
  obtain ⟨E,he,ha⟩ := pointwise_recode hf.1 hd hg hs L hz h V.ann hL
  let p : Q := (E,⟨G,hg⟩)
  exact ⟨out p,Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,he⟩,ha⟩

#print axioms exact_step

end
end BiasRigidity
