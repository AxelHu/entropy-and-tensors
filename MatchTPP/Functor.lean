import MatchTPP.Axes

/-! Marked-axis homomorphisms have exactly the natural bilinear data. -/
noncomputable section
namespace MatchTPP.Axes
open DigitTPP

variable {U V W U' V' W' I : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']

def T (B : U →+ V →+ W) (w : W) : E B := ⟨0,0,w⟩

variable (B : U →+ V →+ W) (D : U' →+ V' →+ W')
  (a : U →+ U') (b : V →+ V') (c : W →+ W')

lemma interchange (u : U) (v : V) : X B u * Y B v = Y B v * X B u * T B (B u v) := by
  apply E.ext <;> simp [X,Y,T]

lemma decompose (x : E B) : Y B x.v * X B x.u * T B x.w = x := by
  apply E.ext <;> simp [X,Y,T]

def marked (f : E B →* E D) :=
  (∀ u, f (X B u) = X D (a u)) ∧ (∀ v, f (Y B v) = Y D (b v)) ∧
    (∀ w, f (T B w) = T D (c w))

theorem universal :
    (∃! f : E B →* E D, marked B D a b c f) ↔ ∀ u v, c (B u v) = D (a u) (b v) := by
  constructor
  · rintro ⟨f,⟨hx,hy,ht⟩,_⟩ u v
    have e := congrArg f (interchange B u v)
    rw [map_mul,map_mul,map_mul,hx,hy,ht,interchange] at e
    exact congrArg E.w (mul_left_cancel e).symm
  intro h
  let f : E B →* E D := MonoidHom.mk' (fun x => ⟨a x.u,b x.v,c x.w⟩)
    (by intro x y; apply E.ext <;> simp [h])
  have hf : marked B D a b c f := by
    unfold marked
    refine ⟨fun u => ?_,fun v => ?_,fun w => ?_⟩ <;> apply E.ext <;> simp [f,X,Y,T]
  refine ⟨f,hf,?_⟩
  rintro g ⟨hx,hy,ht⟩
  apply MonoidHom.ext
  intro x
  rw [← decompose B x,map_mul,map_mul,map_mul,map_mul,hx,hy,ht,hf.1,hf.2.1,hf.2.2]

theorem push (nat : ∀ u v, c (B u v) = D (a u) (b v)) (inj : Function.Injective c)
    {r : I → U} {s : I → V} (h : Matching B r s) :
    UniqueTriple (X D) (Y D) (Z D (a ∘ r) (b ∘ s)) := by
  apply (equivalence _ _ _).mpr
  intro i j
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,← nat,← nat,
    inj.eq_iff,h i j]

end MatchTPP.Axes
