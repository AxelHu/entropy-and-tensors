import FactorialThreshold.Trace

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

lemma passage (hs : cod S = 1) (ha : ¬H ≤ S) :
    cod (cut S H) = cod H := by
  have ht : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
  have := cut_dim S H
  rwa [sup_comm,projects hs ha,ht,add_zero] at this

lemma unique_lift (hs : cod S = 1) (ha : ¬A ≤ S) (hb : ¬B ≤ S)
    (he : cut S A = cut S B) (hl : ¬A ⊓ B ≤ S) :
    A = B := by
  have h1 := passage hs hl
  rw [cut_inf,he,inf_idem, passage hs hb] at h1
  have h2 := passage hs ha
  rw [he,passage hs hb] at h2
  exact (cod_eq inf_le_left (h1.symm.trans h2)).symm.trans (cod_eq inf_le_right h1.symm)

lemma lifts [Finite K] (hs : cod S = 1) (hr : uniform s r) (ha : ∀ U ∈ s, ¬U ≤ S) :
    s.card ≤ Nat.card K ^ r * (reduced S s).card := by
  have hx : ∃ x, x ∉ S := by
    by_contra! h
    have eq : S = ⊤ := top_unique fun x _ => h x
    have ht := cod_add (⊤ : Submodule K V)
    rw [eq] at hs
    simp [hs] at ht
  obtain ⟨x,hx⟩ := hx
  apply Finset.card_le_mul_card_image
  intro Y hY
  have hdim := uniform_cut hr (fun A a => projects hs (ha A a)) _ hY
  let t := s.filter fun U => cut S U = Y
  have exists_code (A : t) : ∃ z : S, x + (z : V) ∈ (A.val : Submodule K V) := by
    have hh := (mem_filter.mp A.property).1
    have h1 : x ∈ A.val ⊔ S := by rw [projects hs (ha A.val hh)]; trivial
    obtain ⟨y,hy,z,hz,hyz⟩ := Submodule.mem_sup.mp h1
    exact ⟨⟨-z,S.neg_mem hz⟩,by change x + -z ∈ _;rw [←hyz,add_neg_cancel_right];exact hy⟩
  choose f hf using exists_code
  let g : t → S ⧸ Y := fun A => Y.mkQ (f A)
  have hi : Injective g := by
    intro A B h
    obtain ⟨hA,hA'⟩ := mem_filter.mp A.property
    obtain ⟨hB,hB'⟩ := mem_filter.mp B.property
    apply Subtype.ext
    apply unique_lift hs (ha _ hA) (ha _ hB) (hA'.trans hB'.symm)
    intro hn
    have hd : f A - f B ∈ Y := (Submodule.Quotient.eq Y).mp h
    rw [←hB'] at hd
    have t1 : x + (f A : V) ∈ B.val := by
      have hd' : (f A : V) - (f B : V) ∈ B.val := hd
      rw [show x + (f A : V) = (x+(f B : V))+((f A : V)-(f B : V)) by abel]
      exact B.val.add_mem (hf B) hd'
    exact hx (by simpa using S.sub_mem (hn (show x + (f A : V) ∈ A.val ⊓ B.val from
      ⟨hf A,t1⟩)) (f A).property)
  haveI : Finite (S ⧸ Y) := Module.finite_of_finite K
  have h1 := Nat.card_le_card_of_injective g hi
  rw [Nat.card_eq_fintype_card,Fintype.card_coe, Module.natCard_eq_pow_finrank (K := K)] at h1
  unfold cod at hdim
  rwa [hdim] at h1


end FactorialThreshold
end
