import Mathlib.Data.Fintype.Prod
import LerayColours.Rows

/-! A finite elimination proof of the required Künneth vanishing over an arbitrary field. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

variable [Fintype V]

def keys (d : ℕ) (z : Pair V k) :=
  (range (d+Fintype.card V+1) ×ˢ (univ : Finset (Finset V))).filter fun e =>
    ∃ s t, z s t ≠ 0 ∧ (e.1 < priority d s ∨ e = key d s t)

lemma Progress.smaller (h : Progress d z w s t) (hl : Leads d z s t) :
    keys d w ⊂ keys d z := by
  have hh (u v) (e : w u v ≠ 0) :
      ∃ u' v', z u' v' ≠ 0 ∧ priority d u = priority d u' ∧
                key d u v = key d u' v' ∧ key d u v ≠ key d s t ∨
        priority d u < priority d s := by
    rcases h u v e with he|⟨he,hne⟩|⟨v',he,hk,hne⟩
    · exact ⟨u,v,.inr he⟩
    · exact ⟨u,v,.inl ⟨he,rfl,rfl,hne⟩⟩
    exact ⟨u,v',.inl ⟨he,rfl,hk,hne⟩⟩
  constructor
  · intro e he
    obtain ⟨hr,u,v,hw,hs⟩ := mem_filter.mp he
    apply mem_filter.mpr
    refine ⟨hr,?_⟩
    obtain ⟨u',v',h'⟩ := hh u v hw
    rcases h' with ⟨hz,hp,hk,_⟩|hp
    · exact ⟨u',v',hz,by rwa [← hp,← hk]⟩
    refine ⟨s,t,hl.1,.inl ?_⟩
    rcases hs with hs|rfl
    · exact hs.trans hp
    exact hp
  intro he
  have hmax : key d s t ∈ keys d z := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_univ _⟩,s,t,hl.1,.inr rfl⟩
    have := card_le_univ s
    simp only [key,priority]
    split <;> omega
  obtain ⟨_,u,v,hw,hs⟩ := mem_filter.mp (he hmax)
  obtain ⟨u',v',h'⟩ := hh u v hw
  rcases h' with ⟨hz,hp,_,hn⟩|hp
  · exact hn (hs.resolve_left (not_lt.mpr (hp.trans_le (hl.2 _ _ hz)))).symm
  rcases hs with hs|hs
  · exact not_lt.mpr hp.le hs
  exact hp.ne (congrArg Prod.fst hs.symm)

theorem Rect.fill {z : Pair V k} (h : Rect a P Q n z) (hp : Middle P) (hq : Middle Q)
    (ha : Bound k P d) (hb : Bound k Q m) (hn : d+m < n) : Primitive a P Q z := by
  by_cases he : ∃ s t, z s t ≠ 0
  swap
  · push Not at he
    refine ⟨0,fun s t hs => (hs rfl).elim,?_⟩
    funext s t
    simp [step,column,Arrow.δ,he]
  let I := (univ : Finset (Finset V × Finset V)).filter fun p => z p.1 p.2 ≠ 0
  have hi : I.Nonempty := by
    obtain ⟨s,t,hs⟩ := he
    exact ⟨(s,t),mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨⟨s,t⟩,hs,hm⟩ := exists_max_image I (fun p => priority d p.1) hi
  have hl : Leads d z s t :=
    ⟨(mem_filter.mp hs).2,fun u v h' => hm (u,v) (mem_filter.mpr ⟨mem_univ _,h'⟩)⟩
  have hfall : Falls a P Q n d z s t := by
    rcases lt_or_ge d (#s) with hd|hd
    · exact h.high hp hq ha hl hd
    exact h.low hp hq hb hn hl hd
  obtain ⟨w,hw,pr,r⟩ := hfall
  exact r (Rect.fill hw hp hq ha hb hn)
termination_by #(keys d z)
decreasing_by exact card_lt_card (pr.smaller hl)

#print axioms Rect.fill

end LerayColours
