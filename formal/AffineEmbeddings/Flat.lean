import AffineEmbeddings.Backward

/-! An affine coincidence and the rank lost at a genuine return. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Flat (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := AffineSubspace ℝ (Emb E F)

def agree (X : Set E) (a a' : Sim E) (b b' : Sim F) : Flat E F where
  carrier := {f | ∀ x ∈ X, ev (push a b f) x = ev (push a' b' f) x}
  smul_vsub_vadd_mem := by
    intro c f g h hf hg hh x hx
    change ev (push a b (c • (f-g)+h)) x = ev (push a' b' (c • (f-g)+h)) x
    rw [push_smul_vsub,push_smul_vsub,ev_smul_vsub,ev_smul_vsub,hf x hx,hg x hx,hh x hx]

variable {S : Flat E F} {X : Set E} {a a' p : Sim E} {b b' q : Sim F}
    {f g : Emb E F}

lemma agree_pair (hfg : S ≤ agree X a a' b b') (hb : b.r = b'.r)
    {x : E} (hx : x ∈ X) (hf : f ∈ S) (hg : g ∈ S) :
    dist (ev f (a'.act x)) (ev g (a'.act x)) = dist (ev f (a.act x)) (ev g (a.act x)) := by
  have h₁ : ev (push a b f) x = ev (push a' b' f) x := hfg hf x hx
  have h₂ : ev (push a b g) x = ev (push a' b' g) x := hfg hg x hx
  have hh := congrArg₂ dist h₁ h₂
  simp only [ev_push,Sim.dist_back,hb] at hh
  exact (mul_left_cancel₀ (inv_ne_zero b'.ne) hh).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma invariant_rev (hinv : ∀ t ∈ S, push p q t ∈ S) :
    ∀ t ∈ S, ∃ s ∈ S, push p q s = t := by
  intro t ht
  let T := affinePush p q
  have hle : S.map T ≤ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact hinv x hx
  have hne : (↑(S.map T) : Set (Emb E F)).Nonempty :=
    ⟨T t,AffineSubspace.mem_map.mpr ⟨t,ht,rfl⟩⟩
  have hinj : Function.Injective T.linear := T.linear_injective_iff.mpr (push_inj p q)
  have he : S.map T = S := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ hne hle
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [AffineSubspace.map_direction]
    exact (Submodule.equivMapOfInjective T.linear hinj S.direction).finrank_eq.symm
  exact AffineSubspace.mem_map.mp (show t ∈ S.map T from he.symm ▸ ht)

def recur (S : Flat E F) (p : Sim E) (q : Sim F) : Flat E F :=
  S ⊓ S.comap (affinePush p q)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma mem_recur : f ∈ recur S p q ↔ f ∈ S ∧ push p q f ∈ S := Iff.rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma recur_le : recur S p q ≤ S := inf_le_left

lemma recur_lt (h : ¬∀ t ∈ S, push p q t ∈ S)
    (hn : (↑(recur S p q) : Set (Emb E F)).Nonempty) :
    Module.finrank ℝ (recur S p q).direction < Module.finrank ℝ S.direction := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (AffineSubspace.direction_le recur_le) ?_
  intro he
  have hh := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le he hn recur_le
  exact h (fun t ht => (mem_recur.mp (show t ∈ recur S p q from hh.symm ▸ ht)).2)

/-- The return has the first test word as a prefix; the anchor is chosen
by cyclically shifting the prefix to the end. -/
lemma no_invariant_flat (hs : S ≤ agree X a a' b b') (hb : b.r = b'.r)
    (sep : ∀ x ∈ X, ev f (a.act x) ≠ ev f (a'.act x)) (c : Sim E)
    (hc : IsCompact X) (hn : X.Nonempty)
    (ha : Set.MapsTo a.act X X)
    (h0 : Set.MapsTo c.act X X)
    (hcat : ∀ x, p.act x = a.act (c.act x)) (hprod : p.r = a.r * c.r)
    (hr : p.r < 1) (hnr : p.r ≠ q.r)
    (hf : f ∈ S) : ¬∀ t ∈ S, push p q t ∈ S := by
  intro hinv
  have hca : (c.chain a).r < 1 := by
    change c.r*a.r < 1
    rwa [mul_comm,← hprod]
  obtain ⟨x,hx,he⟩ := Sim.fixed hca hc hn (by
    intro x hx
    rw [Sim.act_chain]
    exact h0 (ha hx))
  rw [Sim.act_chain] at he
  have hz : p.act (a.act x) = a.act x := by rw [hcat,he]
  exact hnr (undo_resonance hr hz (invariant_rev hinv) hinv
    (fun _ h₁ _ h₂ => agree_pair hs hb hx h₁ h₂) hf (sep x hx))

end AffineEmbeddings
