import BiasSpectrum.PrimeQuotient
import BiasSpectrum.Pullback

/-! The external finite-field input, followed by reduction of an
arbitrary biased atom to one such input and lifting of the factors. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

open Free

structure Cut (s : Slot κ) where
  left : Slot κ
  right : Slot κ
  disjoint : Disjoint left.val right.val
  covers : left.val ∪ right.val = s.val

variable {s : Slot κ} {n : κ → ℕ} {p : ℕ}

omit [Fintype κ] in
lemma Cut.short (c : Cut s) : c.left.val.card < s.val.card ∧ c.right.val.card < s.val.card := by
  rw [←c.covers,Finset.card_union_of_disjoint c.disjoint]
  have h := Finset.card_pos.mpr c.left.property
  have h' := Finset.card_pos.mpr c.right.property
  omega

/-- Qualitative partition-rank theorem over the prime field.
Outside variables are inert. Zero summands may pad a shorter list. -/
def FieldInverse (κ : Type) [DecidableEq κ] [Fintype κ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : Slot κ), 2 ≤ s.val.card → ∀ ε : ℝ, 0 < ε → ∃ r : ℕ,
    ∀ (n : κ → ℕ) (f : Data p n → ZMod p), Atom s f → ε ≤ bias ZMod.stdAddChar f →
      ∃ (c : Fin r → Cut s) (a b : Fin r → Data p n → ZMod p),
        (∀ j, Atom (c j).left (a j)) ∧ (∀ j, Atom (c j).right (b j)) ∧
        ∀ x, f x = ∑ j, a j x * b j x

omit [NeZero N] in
lemma lift_factor (hp : p ∣ N) {f : Data p n → ZMod p} (hf : Atom s f) :
    ∃ a : Data N n → ZMod N, Atom s a ∧
      ∀ x, ZMod.castHom hp (ZMod p) (a x) = f (push (reduce hp n) x) := by
  exact lift_atom (ZMod.castHom hp (ZMod p)).toAddMonoidHom
    (ZMod.castHom_surjective hp) (ZModModule.char_nsmul_eq_zero N) (hf.pull (reduce hp n))

lemma scalar_lift (hp : p ∣ N) (π : A →+ ZMod p) (hπ : Function.Surjective π)
    (ann : ∀ a : A, N • a = 0) :
    ∃ l : ZMod N →+ A, ∀ y, π (l y) = ZMod.castHom hp (ZMod p) y := by
  obtain ⟨a,ha⟩ := hπ 1
  letI := AddCommGroup.zmodModule ann
  let l := packHom (fun y : ZMod N => y • a) (fun u v => add_smul u v a)
  refine ⟨l,?_⟩
  intro y
  change π (y • a) = _
  conv_lhs => rw [←ZMod.natCast_zmod_val y,Nat.cast_smul_eq_nsmul,map_nsmul,ha,Nat.smul_one_eq_cast]
  conv_rhs => rw [←ZMod.natCast_zmod_val y,map_natCast]

theorem prime_correction (hi : FieldInverse κ) (s : Slot κ) (hs : 2 ≤ s.val.card)
    (A : Space N) (ψ : AddChar A.obj ℂ) (hne : ψ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : AddSubgroup A.obj) (r : ℕ) (l : ZMod N →+ A.obj),
      primeLength (Fintype.card L) < primeLength (Fintype.card A.obj) ∧
      ∀ (n : κ → ℕ) (f : Data N n → A.obj), Atom s f → ε ≤ bias ψ f →
        ∃ (c : Fin r → Cut s) (a b : Fin r → Data N n → ZMod N),
          (∀ j, Atom (c j).left (a j)) ∧ (∀ j, Atom (c j).right (b j)) ∧
          ∀ x, f x - l (∑ j, a j x * b j x) ∈ L := by
  obtain ⟨p,hp,hdiv,π,hπ,hk⟩ := prime_quotient ψ hne A.ann
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨l,hl⟩ := scalar_lift hdiv π hπ A.ann
  obtain ⟨r,hr⟩ := hi p s hs ε hε
  refine ⟨π.ker,r,l,ker_length hπ π.ker rfl,?_⟩
  intro n f hf hb
  have hf' := hf.map π
  have hd := reduce_surjective hdiv n
  obtain ⟨g,hg,he⟩ := hf'.factor hd (fun _ _ hx =>
    same_value hdiv (t:=s.val) (u:=fun x => π (f x)) hf' hx)
  have hg' : ε ≤ bias ZMod.stdAddChar g := by
    have h' := law_pullback _ (push_surjective hd) g
    have e : law (fun x => π (f x)) = law g := by
      simpa only [he] using h'
    obtain ⟨i,hi'⟩ := s.property
    refine hb.trans ((character_quotient_bias (input_switch i) (hf.1 i hi') ψ π hk
      ZMod.stdAddChar).trans ?_)
    exact le_of_eq (congrArg (fun u : Law (ZMod p) => ‖u ZMod.stdAddChar‖) e)
  obtain ⟨c,u,v,hu,hv,hsum⟩ := hr n g hg hg'
  choose a ha ha' using fun j => lift_factor hdiv (hu j)
  choose b hb hb' using fun j => lift_factor hdiv (hv j)
  refine ⟨c,a,b,ha,hb,?_⟩
  intro x
  change π (f x - _) = 0
  rw [map_sub,hl,map_sum,sub_eq_zero,←he,hsum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,ha',hb']

#print axioms prime_correction

end
end BiasSpectrum
