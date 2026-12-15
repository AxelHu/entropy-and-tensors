import ExteriorEntropy.Guard

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V] [Finite K] {X : Finset (Dual K V)}
    {b : ℕ}

def largeLinks (X : Finset (Dual K V)) (s : Finset (Submodule K V)) (k a b : ℕ) : Prop :=
  ∀ x ∈ X, x ≠ 0 ∧ ∃ t ⊆ s, t.Nonempty ∧ width t ≤ b ∧
    (∀ H ∈ t, H ≤ x.ker) ∧ a ≤ volume (reduced x.ker t) (k+1)

/-- Select the last slice first. Protect the span supporting it and
enlarge each older guard by this last direction before recursing. -/
theorem batch_hidden (hX : largeLinks X s k a b)
    (hl : ∀ H ∈ l, cod H ≤ b)
    (hc : (l.card+d)*Nat.card K ^ (b+d) < X.card) :
    ∃ S : Submodule K V, cod S = d ∧ (∀ H ∈ l, H ⊔ S = ⊤) ∧
      d*a ≤ finrank K (hidden S s (k+2)) := by
  induction d generalizing b l with
  | zero =>
    exact ⟨⊤,by simpa using cod_add (⊤ : Submodule K V),by simp,by simp⟩
  | succ d ih =>
    have he : l.card*Nat.card K ^ b < X.card := lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.le_add_right ..)
        (Nat.pow_le_pow_right Nat.card_pos (Nat.le_add_right ..))) hc
    obtain ⟨x,hx,ha⟩ := unguarded (fun _ h => (hX _ h).1) hl he
    obtain ⟨hn,t,ht,htn,hb,hh,hv⟩ := hX _ hx
    let g := insert (common t) (l.image fun Y => Y ⊓ x.ker)
    have hg := guard_next l (H := common t) hb hl (point_cod hn)
    have hc' : (g.card + d)*Nat.card K ^ (b+1+d) < X.card := by
      rw [show b+1+d = b+d.succ by omega]
      apply lt_of_le_of_lt _ hc
      exact Nat.mul_le_mul_right _ (by have : g.card ≤ l.card+1 := hg.1;omega)
    have hx' : largeLinks X s k a (b+1) := by
      intro v h
      obtain ⟨hp,f,hf,hfn,hfb,hu,hv⟩ := hX _ h
      exact ⟨hp,f,hf,hfn,Nat.le_succ_of_le hfb,hu,hv⟩
    obtain ⟨S,hS,hg',hcost⟩ := ih hx' hg.2 hc'
    have hs : common t ⊔ S = ⊤ := hg' _ (mem_insert_self ..)
    obtain ⟨U,hU⟩ := htn
    have hxS : x.ker ⊔ S = ⊤ := top_unique (hs.ge.trans
      (sup_le_sup_right ((common_le hU).trans (hh _ hU)) _))
    have heq := cod_lattice x.ker S
    rw [hxS,point_cod hn,hS] at heq
    have htop : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
    refine ⟨x.ker ⊓ S,by omega,fun H hH => transverse_chain (ha H hH)
      (hg' _ (mem_insert_of_mem (mem_image_of_mem _ hH))),?_⟩
    have hloss := hidden_step ht le_rfl hh hs k
    rw [point_cod hn,one_mul] at hloss
    rw [Nat.succ_mul]
    exact (Nat.add_le_add hcost hv).trans hloss

theorem batch (hr : uniform s r) (hrb : r ≤ b)
    (hX : largeLinks X s k a b)
    (hc : (width s+d)*Nat.card K ^ (b+d) < X.card) :
    (width s - d) * r.choose (k+2) + r*(d*a) ≤ r*volume s (k+2) := by
  obtain ⟨l,hl,he,hd⟩ := anchor s
  have hc' : (l.card+d)*Nat.card K ^ (b+d) < X.card :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hd d)).trans_lt hc
  obtain ⟨S,hS,hs,hk⟩ := batch_hidden hX (fun H h => (hr H (hl h)).le.trans hrb) hc'
  have hu := uniform_cut (show uniform l r from fun _ h => hr _ (hl h)) hs
  have hw := width_cut l S
  have hwt := cod_antitone (le_sup_left : S ≤ S ⊔ common l)
  have hwl : width l = width s := by rw [width,he];rfl
  have hw' : width s - d ≤ width (reduced S l) := by omega
  have hv := image_cost (pull S.subtype (k+2)) (bands s (k+2))
  rw [project_all] at hv
  have hsub := Submodule.finrank_mono
    (bands_mono (image_subset_image hl : reduced S l ⊆ reduced S s) (k+2))
  have hx := ((Nat.mul_le_mul_right _ hw').trans (baseline hu (k+1))).trans
    (Nat.mul_le_mul_left r hsub)
  exact (Nat.add_le_add hx (Nat.mul_le_mul_left r hk)).trans
    (by rw [←mul_add];exact Nat.mul_le_mul_left r hv.le)


end ExteriorEntropy
end
