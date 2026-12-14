import PolynomialSpectrum.Coded

/-! Gather all lower-degree characters and retain their common kernel. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {A : Type} [AddCommGroup A] {V : ∀ n, X n →+ X n}

def quiet (d : ℕ) (u : Ultrafilter ℕ) (V : ∀ n, X n →+ X n)
    (P : ∀ n, X n → A) : AddSubgroup A :=
  ⨅ χ : {χ : AddChar A ℂ // Coded d u V (fun n x => χ (P n x))}, charKernel χ.val

lemma quiet_kills {P : ∀ n, X n → A} {x : A} (hx : x ∈ quiet d u V P)
    (χ : AddChar A ℂ) (hc : Coded d u V (fun n x => χ (P n x))) : χ x = 1 :=
  AddSubgroup.mem_iInf.mp hx ⟨χ,hc⟩

lemma dependent_pi {ι : Type} {B : ι → Type} [∀ i, AddCommGroup (B i)]
    {U : Type} [AddCommGroup U] {F : U → ∀ i, B i}
    (h : ∀ i, Poly d (fun x => F x i)) : Poly d F := by
  induction d generalizing F with
  | zero =>
    simp only [Poly] at *
    exact fun x y => funext fun i => h i x y
  | succ d ih =>
    exact poly_succ.mpr fun a => ih (F:=diff F a) fun i => poly_succ.mp (h i) a

lemma dependent_good {ι : Type} {B : ι → Type} [∀ i, AddCommGroup (B i)]
    {U : Type} [AddCommGroup U] {W : U →+ U} {F : U → ∀ i, B i}
    (h : ∀ i, Good W d (fun x => F x i)) : Good W d F :=
  ⟨dependent_pi fun i => (h i).poly, fun x y z => funext fun i => (h i).flat x y z⟩

variable [Fintype A]

theorem bundle (d : ℕ) (u : Ultrafilter ℕ) (V : ∀ n, X n →+ X n)
    (P : ∀ n, X n → A) :
    ∃ (B : Alphabet) (Q : ∀ n, X n → B.obj) (θ : B.obj → A),
      (∀ n, Good (V n) d (Q n)) ∧
      ∀ᶠ n in u, ∀ x, P n x - θ (Q n x) ∈ quiet d u V P := by
  let I := {χ : AddChar A ℂ // Coded d u V (fun n x => χ (P n x))}
  choose B Q θ hQ he using fun i : I => i.property
  let C : Alphabet := {obj:=∀ i, (B i).obj}
  let R (n : ℕ) (x : X n) : C.obj := fun i => Q i n x
  let g (n : ℕ) (b : C.obj) := if h : ∃ x, R n x = b then P n h.choose else 0
  obtain ⟨g',hg⟩ := fixed u g
  have h₀ : ∀ᶠ n in u, ∀ i : I, ∀ x, i.val (P n x) = θ i (Q i n x) := by
    simpa using (eventually_all_finite (finite_univ : (univ : Set I).Finite)
      (p:=fun i n => ∀ x, i.val (P n x) = θ i (Q i n x))).mpr (fun i _ => he i)
  refine ⟨C,R,g',fun n => dependent_good fun i => hQ i n,?_⟩
  filter_upwards [h₀,hg] with n hn hg' x
  rw [←hg']
  have ht : ∃ y, R n y = R n x := ⟨x,rfl⟩
  rw [show g n (R n x) = P n ht.choose by simp [g,ht]]
  apply AddSubgroup.mem_iInf.mpr
  intro i
  have eq : Q i n ht.choose = Q i n x := congrFun ht.choose_spec i
  change i.val (P n x - P n ht.choose) = 1
  have hχ : i.val (P n x) = i.val (P n ht.choose) := by rw [hn i,hn i,eq]
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,hχ,←AddChar.map_add_eq_mul,
    add_neg_cancel,AddChar.map_zero_eq_one]

end PolynomialSpectrum
