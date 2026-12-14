import PolynomialSpectrum.Axis
import PolynomialSpectrum.Restrictions

/-! Specializing an affine table to a single axis. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {A : Type} [AddCommGroup A] {P : ∀ n, X n × Y n → A}
  {U V : Type} [AddCommGroup U] [AddCommGroup V] {M : ℕ} [NeZero M]

def probe {B : Type} [AddCommGroup B] (q : U →+ ZMod M) (ann : ∀ x : B, M • x = 0) :
    B →+ (U →+ B) :=
  packHom (fun x => (axis ann x).comp q) (by
    intro a b
    ext s
    change axis ann (a+b) (q s) = axis ann a (q s) + axis ann b (q s)
    simp only [axis_apply,smul_add])

def probeX {B C : Type} [AddCommGroup B] [AddCommGroup C] (V : Type)
    [AddCommGroup V] (q : U →+ ZMod M) (ann : ∀ x : B, M • x = 0) :
    B × C →+ Row U V B C :=
  ((0 : B × C →+ B).prod ((probe q ann).comp (AddMonoidHom.fst B C))).prod 0

def probeY {B C : Type} [AddCommGroup B] [AddCommGroup C] (U : Type)
    [AddCommGroup U] (q : V →+ ZMod M) (ann : ∀ y : C, M • y = 0) :
    B × C →+ Row U V B C :=
  ((AddMonoidHom.fst B C).prod 0).prod ((probe q ann).comp (AddMonoidHom.snd B C))

def weights {T : Type} (f : T → ℕ) : A →+ (T → A) :=
  packHom (fun a t => f t • a) (fun _ _ => funext fun t => smul_add (f t) _ _)

lemma rows_x {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (V : Type) [AddCommGroup V] (q : U →+ ZMod M)
    (ann : ∀ x : B, M • x = 0) (p : B × C) :
    probeX V q ann (vert B C p) = vert _ _ (probeX V q ann p) :=
  Prod.ext (Prod.ext rfl (map_zero (probe q ann))) rfl

lemma rows_y {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (U : Type) [AddCommGroup U] (q : V →+ ZMod M)
    (ann : ∀ y : C, M • y = 0) (p : B × C) :
    probeY U q ann (vert B C p) = vert _ _ (probeY U q ann p) := rfl

omit [AddCommGroup A] in
lemma horizontal_formula {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (F : B × C → A) (q : U →+ ZMod M)
    (ann : ∀ x : B, M • x = 0) (p : B × C) (z : U × V) :
    tab F (probeX V q ann p) z = F ((q z.1).val • p.1,0) := by
  change F (0 + axis ann p.1 (q z.1),0) = _
  rw [zero_add,axis_apply]

lemma vertical_formula {B C : Type} [AddCommGroup B] [AddCommGroup C]
    {F : B × C → A} (hf : Split d F) (q : V →+ ZMod M)
    (ann : ∀ y : C, M • y = 0) (p : B × C) (z : U × V) :
    tab F (probeY U q ann p) z - tab F (probeY U q ann (p.1,0)) z =
      (q z.2).val • slope F p := by
  change F (p.1+0,axis ann p.2 (q z.2)) - F (p.1+0,axis ann 0 (q z.2)) = _
  rw [add_zero,axis_apply,axis_apply,smul_zero]
  exact hf.nsmul_slope _ _ _

end PolynomialSpectrum
