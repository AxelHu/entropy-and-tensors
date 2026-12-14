import PolynomialSpectrum.Moves
import PolynomialSpectrum.Probes

/-! Testing a whole pattern by one direction in the original domain. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {A : Type} [AddCommGroup A] {P : ∀ n, X n × Y n → A}
  {U V : Type} [AddCommGroup U] [AddCommGroup V] {M : ℕ} [NeZero M]

lemma vertical_move (hp : ∀ n, Split (d+1) (P n)) (q : V →+ ZMod M)
    (ann : ∀ n, ∀ y : Y n, M • y = 0) {a : A} (ha : a ∈ vertical d u P) :
    (fun z : U × V => (q z.2).val • a) ∈ moves d u P U V := by
  let W : A →+ (U × V → A) := weights (fun z => (q z.2).val)
  apply AddSubgroup.mem_iInf.mpr
  intro w
  apply quiet_kills ha (w.val.compAddMonoidHom W)
  let T (n : ℕ) (p : X n × Y n) := tab (P n) (probeY U q (ann n) p)
  have ht : Coded d u (marks X Y) (fun n p => w.val (T n p)) :=
    w.property.pull (fun n => probeY U q (ann n)) (fun n => rows_y U q (ann n))
  have h₀ : Coded d u (marks X Y) (fun n p => w.val (T n (p.1,0))) :=
    ht.pull (fun n => (AddMonoidHom.id (X n)).prodMap (0 : Y n →+ Y n)) (fun _ _ => rfl)
  apply (ht.char_sub h₀).congr
  intro n p
  change w.val (T n p - T n (p.1,0)) = w.val (W (slope (P n) p))
  exact congrArg w.val (funext fun z => vertical_formula (hp n) q (ann n) p z)

variable [Fintype U] [Fintype V] [Fintype A]

lemma horizontal_move (hp : ∀ n, Split (d+1) (P n)) (q : U →+ ZMod M)
    (ann : ∀ n, ∀ x : X n, M • x = 0) {a : A} (ha : a ∈ horizontal d u P) :
    (fun z : U × V => (q z.1).val^(d+1) • a) ∈ moves d u P U V := by
  let W : A →+ (U × V → A) := weights (fun z => (q z.1).val^(d+1))
  apply AddSubgroup.mem_iInf.mpr
  intro w
  apply quiet_kills ha (w.val.compAddMonoidHom W)
  let T (n : ℕ) (p : X n × Y n) := tab (P n) (probeX V q (ann n) p)
  have ht : Coded d u (marks X Y) (fun n p => w.val (T n p)) :=
    w.property.pull (fun n => probeX V q (ann n)) (fun n => rows_x V q (ann n))
  let E (n : ℕ) (p : X n × Y n) := T n p - W (leftPart (P n) p)
  have he (n : ℕ) : Split d (E n) := by
    apply good_pi.mpr
    intro z
    have hs : Poly (d+1) (fun x => P n (x,0)) :=
      (hp n).poly.pull ((AddMonoidHom.id _).prod 0)
    convert Split.constant_y (Y:=Y n) (dilation hs (q z.1).val) using 1
    funext p
    change tab (P n) (probeX V q (ann n) p) z - (q z.1).val^(d+1) • P n (p.1,0) = _
    rw [horizontal_formula]
  apply (ht.char_sub (Coded.of_good he w.val)).congr
  intro n p
  change w.val (T n p - E n p) = w.val (W (leftPart (P n) p))
  unfold E
  rw [sub_sub_cancel]

end PolynomialSpectrum
