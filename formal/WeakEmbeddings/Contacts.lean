import WeakEmbeddings.Reader

/-! A bounded number of visible departures, counting set boundaries and coding ambiguities separately. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A Ω : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F} {s : ℕ → ℝ} {y : Ω → F}
    {T i j k : ℕ} {f : Ω → ℕ → Sim F} {a : Ω} {x : F} {r : ℝ}

def Escapes (Y : Set F) (f : Ω → ℕ → Sim F) (a : Ω) (i j : ℕ)
    (x : F) (r : ℝ) : Prop :=
  ∃ z, (f a i).back z ∈ Y ∧ (f a j).back z ∉ Y ∧ dist z x ≤ r

def Rival (y : Ω → F) (f : Ω → ℕ → Sim F) (a : Ω) (i j : ℕ)
    (x : F) (r : ℝ) : Prop :=
  ∃ b, f b i = f a i ∧ f b j ≠ f a j ∧ dist (y b) x ≤ r

def contacts (Y : Set F) (y : Ω → F) (f : Ω → ℕ → Sim F) (a : Ω)
    (i : ℕ) (x : F) (r : ℝ) : Finset ℕ :=
  (range i).filter fun k => Escapes Y f a k (k+1) x r ∨ Rival y f a k (k+1) x r

lemma Reads.up (h : Reads ψ Y s y T f) (hy : Attr ψ Y)
    (hij : i ≤ j) (hj : j ≤ T) (hx : (f a j).back x ∈ Y) : (f a i).back x ∈ Y :=
  decrease_back hy (h.follows a i j hij hj) hx

lemma count_link {ι : Type*} {U : Finset ℕ} {V : Finset ι} (P : ℕ → ι → Prop)
    (h : ∀ k ∈ U, ∃ p ∈ V, P k p)
    (d : ∀ j ∈ U, ∀ k ∈ U, j < k → ∀ p, P j p → P k p → False) :
    #U ≤ #V := by
  let g : U → ι := fun z => (h _ z.2).choose
  have hg (z : U) : g z ∈ V ∧ P z (g z) := (h _ z.2).choose_spec
  have hinj : Set.InjOn g ↑(univ : Finset U) := by
    intro i _ j _ he
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (d _ i.2 _ j.2 l _ (hg i).2 (he.symm ▸ (hg j).2)).elim
    · exact Subtype.ext l
    exact (d _ j.2 _ i.2 l _ (hg j).2 (he ▸ (hg i).2)).elim
  simpa using card_le_card_of_injOn g (show Set.MapsTo g ↑(univ : Finset U) ↑V
    from fun z _ => (hg z).1) hinj

lemma Reads.escapes [Fintype A] (h : Reads ψ Y s y T f) (hy : Attr ψ Y)
    (dec : Antitone s) (hi : i ≤ T) (hs : 0 < s i) (a : Ω)
    {V : Finset (Sim F)} (hv : ∀ p, Node ψ (s i) p → ∀ z,
      p.back z ∈ Y → dist z x ≤ r → p ∈ V) :
    #((range i).filter fun k => Escapes Y f a k (k+1) x r) ≤ #V := by
  apply count_link fun k p =>
    (∀ z, p.back z ∈ Y → (f a k).back z ∈ Y) ∧
    (∃ z, p.back z ∈ Y ∧ (f a (k+1)).back z ∉ Y)
  · intro k hk
    obtain ⟨hk,z,hz,hz',hd⟩ := mem_filter.mp hk
    have kl := mem_range.mp hk
    obtain ⟨p,hp,hpb⟩ := Node.stop hy (div_pos hs (f a k).pos) hz
    have hh := ((h.valid a k (by omega)).1.join hp (dec kl.le))
    refine ⟨_,hv _ hh z (by rw [Sim.back_chain];exact hpb) hd,?_,
      z,by rw [Sim.back_chain];exact hpb,hz'⟩
    intro w hw
    rw [Sim.back_chain] at hw
    simpa only [Sim.act_back] using hp.maps hy hw
  intro j _ k hk hjk p hj hp
  obtain ⟨z,hz,hz'⟩ := hj.2
  have := mem_range.mp (mem_filter.mp hk).1
  exact hz' (h.up hy hjk (by omega) (hp.1 z hz))

lemma Reads.rivals (h : Reads ψ Y s y T f) (hi : i ≤ T) (a : Ω)
    {V : Finset (Sim F)} (hv : ∀ p, Node ψ (s i) p → ∀ z,
      p.back z ∈ Y → dist z x ≤ r → p ∈ V) :
    #((range i).filter fun k => Rival y f a k (k+1) x r) ≤ #V := by
  apply count_link fun k p => ∃ b, f b i = p ∧ f b k = f a k ∧ f b (k+1) ≠ f a (k+1)
  · intro k hk
    obtain ⟨_,b,hb,hb',hd⟩ := mem_filter.mp hk
    have hh := h.valid b i hi
    exact ⟨_,hv _ hh.1 _ hh.2 hd,b,rfl,hb,hb'⟩
  intro j _ k hk hjk p hj hp
  obtain ⟨b,hb,_,hb'⟩ := hj
  obtain ⟨c,hc,he,_⟩ := hp
  have := mem_range.mp (mem_filter.mp hk).1
  exact hb' (h.earlier b a _ k hjk (by omega)
    ((h.earlier b c k i (by omega) hi (hb.trans hc.symm)).trans he))

lemma Reads.card_contacts [Fintype A] (h : Reads ψ Y s y T f) (hy : Attr ψ Y)
    (dec : Antitone s) (hi : i ≤ T) (hs : 0 < s i) (a : Ω)
    {C : ℝ} {M : ℕ} (hc : ClusterAt ψ Y C M) :
    #(contacts Y y f a i x (C*s i)) ≤ 2*M := by
  obtain ⟨V,hV,hv⟩ := Node.lists hc hs x
  rw [contacts,filter_or,two_mul]
  exact (card_union_le _ _).trans (add_le_add
    ((h.escapes hy dec hi hs a hv).trans hV) ((h.rivals hi a hv).trans hV))

end WeakEmbeddings
