import WeakEmbeddings.Cluster

/-! A node is a stopping similarity, not a word. Concatenation and prefix extraction. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F} {p q w : Sim F} {r s : ℝ}

lemma sim_ext (hr : p.r = q.r) (hf : ∀ x, p.act x = q.act x) : p = q := by
  obtain ⟨r,hr',U,b⟩ := p
  obtain ⟨s,hs',V,c⟩ := q
  change r = s at hr
  subst s
  have he := hf 0
  simp [Sim.act] at he
  subst c
  have hUV : U = V := by
    ext x
    specialize hf x
    simp only [Sim.act,add_right_inj] at hf
    simpa [inv_smul_smul₀ hr'.ne'] using congrArg (fun y => r⁻¹ • y) hf
  subst V
  rfl

@[simp] lemma chain_r (p q : Sim F) : (p.chain q).r = p.r*q.r := rfl

lemma chain_assoc (p q w : Sim F) : (p.chain q).chain w = p.chain (q.chain w) :=
  sim_ext (by simp [mul_assoc]) (by simp)

@[simp] lemma chain_unit (p : Sim F) : p.chain (Sim.unit F) = p :=
  sim_ext (by simp) (by simp)

@[simp] lemma unit_chain (p : Sim F) : (Sim.unit F).chain p = p :=
  sim_ext (by simp) (by simp)

lemma chain_inj (h : p.chain q = p.chain w) : q = w := by
  refine sim_ext (mul_left_cancel₀ p.ne (congrArg Sim.r h)) ?_
  intro x
  apply p.inj
  rw [← Sim.act_chain,h,Sim.act_chain]

lemma word_chain (ψ : A → Sim F) (u v : List A) :
    word ψ (u++v) = (word ψ u).chain (word ψ v) :=
  sim_ext (word_r_cat _ _ _) (fun x => (word_act_cat _ _ _ _).trans (Sim.act_chain _ _ x).symm)

lemma split_cut {v : List A} (h : Cut ψ r v) (hr : r ≤ s) :
    ∃ u w, v = u++w ∧ Cut ψ s u ∧ Cut ψ (r/(word ψ u).r) w := by
  induction v generalizing r s with
  | nil => exact ⟨[],[],rfl,le_trans h hr,by simpa using h⟩
  | cons i v ih =>
    by_cases hs : 1 ≤ s
    · exact ⟨[],_,rfl,hs,by simpa using h⟩
    obtain ⟨u,w,he,h₁,h₂⟩ := ih h.2 (div_le_div_of_nonneg_right hr (ψ i).pos.le)
    exact ⟨i::u,w,by rw [he,List.cons_append],⟨lt_of_not_ge hs,h₁⟩,
      by rw [word_r_cons,← div_div]; exact h₂⟩

def Node (ψ : A → Sim F) (s : ℝ) (p : Sim F) : Prop :=
  ∃ v, Cut ψ s v ∧ word ψ v = p

lemma Node.upper (h : Node ψ s p) : p.r ≤ s := by
  obtain ⟨v,hv,rfl⟩ := h
  exact hv.upper

lemma Node.lower {b : ℝ} (h : Node ψ s p) (hb : ∀ i, b ≤ (ψ i).r) (hs : s < 1) :
    b*s < p.r := by
  obtain ⟨v,hv,rfl⟩ := h
  exact hv.lower hb hs

lemma Node.maps (h : Node ψ s p) (hy : Attr ψ Y) : Set.MapsTo p.act Y Y := by
  obtain ⟨v,_,rfl⟩ := h
  exact hy.maps_word v

lemma Node.split (h : Node ψ r p) (hr : r ≤ s) :
    ∃ q w : Sim F, Node ψ s q ∧ Node ψ (r/q.r) w ∧ p = q.chain w := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨u,w,hv,hu,hw⟩ := split_cut hv hr
  exact ⟨_,_,⟨u,hu,rfl⟩,⟨w,hw,rfl⟩,by rw [hv,word_chain]⟩

lemma Node.join (hp : Node ψ s p) (hq : Node ψ (r/p.r) q) (hr : r ≤ s) :
    Node ψ r (p.chain q) := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  exact ⟨u++v,hu.cat hv hr,word_chain _ _ _⟩

lemma Node.top (h : Node ψ s p) (hs : 1 ≤ s) : p = Sim.unit F := by
  obtain ⟨v,hv,rfl⟩ := h
  cases v with
  | nil => rfl
  | cons i v => exact (hv.1.not_ge hs).elim

lemma Node.stop (hy : Attr ψ Y) [Fintype A] (hs : 0 < s) {x : F} (hx : x ∈ Y) :
    ∃ p : Sim F, Node ψ s p ∧ p.back x ∈ Y := by
  obtain ⟨_,u,_,hu,h⟩ := hy.ratios
  obtain ⟨v,hv,hv'⟩ := hy.stop (fun i => (h i).2) hu hs hx
  exact ⟨_,⟨v,hv,rfl⟩,cyl.back hv'⟩

lemma Node.lists {M : ℕ} {C : ℝ} (hc : ClusterAt ψ Y C M) (hs : 0 < s) (x : F) :
    ∃ T : Finset (Sim F), #T ≤ M ∧ ∀ p, Node ψ s p → ∀ y,
      p.back y ∈ Y → dist y x ≤ C*s → p ∈ T := by
  obtain ⟨T,ht,h⟩ := hc s hs x
  refine ⟨T,ht,?_⟩
  rintro _ ⟨v,hv,rfl⟩ y hy
  exact h v hv y (cyl.of_back hy)

end WeakEmbeddings
