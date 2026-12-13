import OddCyclic.Augment

/-! # The finite commutative ring of translation operators on a shift span -/
namespace OddCyclic
open AddSubgroup
noncomputable section
variable {L W : Type*} [CommGroup L] [AddCommGroup W] (f : L → W)

def translate (s : L) : L → W := fun x => f (x*s)
def orbit : AddSubgroup (L → W) := closure (Set.range (translate f))
def base : orbit f := ⟨f, by
  apply AddSubgroup.subset_closure
  exact ⟨1,funext fun x => by simp [translate]⟩⟩

lemma stable (s : L) (g : orbit f) : translate (g:L → W) s ∈ orbit f := by
  obtain ⟨g,hg⟩ := g
  change translate g s ∈ orbit f
  induction hg using closure_induction with
  | mem g h =>
    obtain ⟨t,rfl⟩ := h
    apply AddSubgroup.subset_closure
    exact ⟨s*t,funext fun x => by simp [translate,mul_assoc]⟩
  | zero => exact (orbit f).zero_mem
  | add _ _ _ _ h k => exact (orbit f).add_mem h k
  | neg _ _ h => exact (orbit f).neg_mem h

def shift : L →* AddMonoid.End (orbit f) where
  toFun s := AddMonoidHom.mk' (fun g => ⟨translate (g:L → W) s,stable f s g⟩)
    (fun _ _ => rfl)
  map_one' := AddMonoidHom.ext fun g => Subtype.ext (funext fun x => by
    change g.val (x*1) = g.val x; rw [mul_one])
  map_mul' s t := AddMonoidHom.ext fun g => Subtype.ext (funext fun x => by
    change g.val (x*(s*t)) = g.val ((x*s)*t); rw [mul_assoc])

def shifts : Subring (AddMonoid.End (orbit f)) := Subring.closure (Set.range (shift f))

instance shiftsComm : CommRing (shifts f) :=
  Subring.closureCommRingOfComm (s := Set.range (shift f)) (by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    rw [←map_mul,←map_mul,mul_comm s t])

instance shiftsFinite [Finite L] [Finite W] : Finite (shifts f) := by
  letI : Finite (AddMonoid.End (orbit f)) :=
    Finite.of_injective (fun p : AddMonoid.End (orbit f) => ⇑p) DFunLike.coe_injective
  exact inferInstanceAs (Finite {p : AddMonoid.End (orbit f) // p ∈ shifts f})

def T : L →* shifts f :=
  (shift f).codRestrict (shifts f).toSubmonoid (fun s => Subring.subset_closure ⟨s,rfl⟩)

lemma shiftsTwo (two : Function.Injective (fun w : W => w+w)) :
    Function.Injective (fun r : shifts f => 2*r) := by
  intro a b h
  dsimp only at h
  have h' : a+a=b+b := (two_mul a).symm.trans (h.trans (two_mul b))
  exact Subtype.ext (AddMonoidHom.ext fun g => Subtype.ext (funext fun x =>
    two (congrArg (fun r : shifts f => (r.val g).val x) h')))

lemma cyclicVector {r t : shifts f} (h : r.val (base f) = t.val (base f)) : r=t := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  rintro ⟨g,hg⟩
  induction hg using closure_induction with
  | mem g hg =>
    obtain ⟨s,rfl⟩ := hg
    change (r * T f s).val (base f) = (t * T f s).val (base f)
    rw [mul_comm r,mul_comm t]
    exact congrArg (T f s).val h
  | zero => exact (map_zero r.val).trans (map_zero t.val).symm
  | add x y hx hy h k =>
    change r.val (⟨x,hx⟩+⟨y,hy⟩) = t.val (⟨x,hx⟩+⟨y,hy⟩)
    rw [map_add,map_add]
    exact congrArg₂ (·+·) h k
  | neg x hx h =>
    change r.val (-⟨x,hx⟩) = t.val (-⟨x,hx⟩)
    rw [map_neg,map_neg]
    exact congrArg Neg.neg h

end
end OddCyclic
