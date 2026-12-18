import BinaryHyperplanes.ExactSyndrome
import BinaryHyperplanes.DeterminantSyndrome
import BinaryHyperplanes.GramRank

/-! Section 5: transport the actual determinant along the diagonal
and transverse coordinates to the finite Boolean cube. -/

noncomputable section
open Finset Module Function

namespace BinaryHyperplanes.ExactDistance

variable {I W : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup W] [Module K W] {w : I→I→W}

omit [Fintype I] [DecidableEq I] in
private theorem eval_bijective (z : Dual K W) (q : W) (qz : z q=1)
    (diag : ∀ i,z (w i i)=0)
    (uniq : ∀ c : Dual K W,(∀ i,c (w i i)=0) → c=0 ∨ c=z)
    (onto : ∀ a : I→K,∃ c : Dual K W,∀ i,c (w i i)=a i) :
    Bijective (fun c : Dual K W => ((fun i => c (w i i)),c q)) := by
  constructor
  · intro c d h
    have d0 (i : I) : (c-d) (w i i)=0 := by
      have hi := congrFun (congrArg Prod.fst h) i
      exact sub_eq_zero.mpr hi
    rcases uniq (c-d) d0 with h0|hz
    · exact sub_eq_zero.mp h0
    · have hq := congrArg Prod.snd h
      change c q=d q at hq
      have e := congrArg (fun f : Dual K W => f q) hz
      simp [hq,qz] at e
  · rintro ⟨a,t⟩
    obtain ⟨d,hd⟩ := onto a
    by_cases h : d q=t
    · exact ⟨d,Prod.ext (funext hd) h⟩
    · refine ⟨d+z,Prod.ext (funext (fun i => by simp [hd i,diag i])) ?_⟩
      change d q+z q=t
      rw [qz]
      rcases bit (d q) with hl|hl <;> rcases bit t with hr|hr
      · exact (h (hl.trans hr.symm)).elim
      · simp [hl,hr]
      · simp [hl,hr,twice]
      · exact (h (hl.trans hr.symm)).elim

private theorem point_bijective : Bijective (Syndrome.fromPoint : ((I→K)×K)→_) := by
  refine ⟨Syndrome.fromPoint_injective,?_⟩
  intro A
  let u : (I→K)×K := ((fun i => Syndrome.atBit A (some i)),Syndrome.atBit A none)
  refine ⟨u,?_⟩
  apply Finset.ext
  intro i
  have e := Syndrome.fromPoint_atBit u i
  have ev : Syndrome.pointBit u i=Syndrome.atBit A i := by cases i <;> rfl
  simp only [ev,Syndrome.atBit] at e
  by_cases hi : i∈A <;> by_cases hj : i∈Syndrome.fromPoint u <;> simp_all

private def dualCoordinates (z : Dual K W) (q : W) (qz : z q=1)
    (diag : ∀ i,z (w i i)=0)
    (uniq : ∀ c : Dual K W,(∀ i,c (w i i)=0) → c=0 ∨ c=z)
    (onto : ∀ a : I→K,∃ c : Dual K W,∀ i,c (w i i)=a i) :
    Dual K W ≃ Finset (Option I) :=
  (Equiv.ofBijective _ (eval_bijective z q qz diag uniq onto)).trans
    (Equiv.ofBijective _ point_bijective)

variable [Fintype (Dual K W)]

/-- The actual determinant has exactly this distance in the coordinates
specified in the paper. The paper's rank hypotheses reduce the
value to an explicit expression in N. -/
theorem determinant_distance (sym : ∀ i j,w i j=w j i)
    (dim : finrank K W=Fintype.card I+1) (big : 4≤finrank K W)
    (z : Dual K W) (q : W) (qz : z q=1)
    (diag : ∀ i,z (w i i)=0)
    (uniq : ∀ c : Dual K W,(∀ i,c (w i i)=0) → c=0 ∨ c=z)
    (onto : ∀ a : I→K,∃ c : Dual K W,∀ i,c (w i i)=a i)
    (ranklo : Fintype.card I-1≤Matrix.rank (fun i j : I => z (w i j))) :
    let e := dualCoordinates z q qz diag uniq onto
    let D := fun X => (pencil w (e.symm X)).det
    let r := 2*((finrank K W-1)/2)+2
    (∃ g, Syndrome.ReedMuller g ∧ Syndrome.hamming D g=r) ∧
      ∀ g, Syndrome.ReedMuller g → r≤Syndrome.hamming D g := by
  classical
  dsimp only
  let e := dualCoordinates z q qz diag uniq onto
  let D := fun X => (pencil w (e.symm X)).det
  let C : Matrix I I K := fun i j => z (w i j)
  let p : I→K := fun i => ∑ c : Dual K W,(pencil w c).det*c q*c (w i i)
  have nz : z≠0 := fun zz => by simp [zz] at qz
  have es (c : Dual K W) (i : I) : Syndrome.atBit (e c) (some i)=c (w i i) :=
    Syndrome.fromPoint_atBit _ _
  have en (c : Dual K W) : Syndrome.atBit (e c) none=c q :=
    Syndrome.fromPoint_atBit _ _
  have sum (f : Finset (Option I)→K) :
      (∑ X,D X*f X)=∑ c : Dual K W,(pencil w c).det*f (e c) := by
    symm
    apply Fintype.sum_equiv e
    intro c
    simp [D]
  have stat : Syndrome.Stats D C p := by
    constructor
    · rw [←show (∑ X,D X*(1:K))=∑ X,D X by simp,sum]
      simpa only [mul_one] using DeterminantSyndrome.determinant_even w dim
    · rw [sum]
      simpa only [en,mul_comm] using DeterminantSyndrome.determinant_transverse_from_coordinates sym dim z q qz diag uniq onto
    · intro i
      rw [sum]
      simpa only [es] using DeterminantSyndrome.determinant_diagonal_first_moment sym dim z nz diag uniq onto i
    · intro i
      simp_rw [mul_assoc]
      rw [sum]
      simp only [en,es,p,mul_assoc]
    · intro i j
      simp_rw [mul_assoc]
      rw [sum]
      simpa only [es,C,mul_assoc] using DeterminantSyndrome.determinant_second_moment sym dim z nz diag uniq onto i j
  have N3 : 3≤Fintype.card (Option I) := by
    rw [Fintype.card_option]
    omega
  have rankhi := C.rank_le_card_width
  have er := (Alternating.simplex_gram C (fun i j => congrArg z (sym i j)) diag).1
  have pos : 0<C.rank := by change Fintype.card I-1≤C.rank at ranklo; omega
  have ex := Syndrome.exact_distance D C p N3 stat (fun i j => congrArg z (sym i j)) diag pos
  have rk : C.rank+2 = 2*((finrank K W-1)/2)+2 := by
    change Fintype.card I-1≤C.rank at ranklo
    obtain ⟨j,hj⟩ := er
    omega
  rwa [rk] at ex


section Intrinsic

variable {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [FiniteDimensional K W]

omit [DecidableEq I] [Fintype (Dual K W)] [FiniteDimensional K V] [FiniteDimensional K W] in
private theorem thin_rank (B : V→ₗ[K] V→ₗ[K] W) (b : Basis I K V)
    (z : Dual K W) (nz : z≠0) (sym : ∀ x y,B x y=B y x) (thin : Thin B) :
    Fintype.card I-1 ≤ Matrix.rank (fun i j : I => z (table B b i j)) := by
  classical
  obtain ⟨l,hl⟩ := supplement thin z nz
  let C : Matrix I I K := fun i j => z (table B b i j)
  let G : V→ₗ[K] (LinearMap.range C.mulVecLin)×K :=
    (C.mulVecLin.rangeRestrict.comp b.equivFun.toLinearMap).prod l
  have inj : Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro x h
    have xc : C.mulVecLin (b.equivFun x)=0 :=
      congrArg (fun y : (LinearMap.range C.mulVecLin)×K => y.1.val) h
    have xl : l x=0 := congrArg Prod.snd h
    apply hl x _ xl
    have row (i : I) : z (B x (b i))=0 := by
      rw [sym x (b i)]
      have e := congrFun xc i
      change (∑ j, C i j * b.repr x j)=0 at e
      conv_lhs => rw [←b.sum_repr x]
      simp only [map_sum,map_smul,smul_eq_mul]
      simpa only [C,table,mul_comm] using e
    have all : z.comp (B x)=0 := b.ext row
    exact fun y => LinearMap.congr_fun all y
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_eq_card_basis b,Module.finrank_prod,Module.finrank_self] at h
  change Fintype.card I ≤ C.rank+1 at h
  change Fintype.card I-1≤C.rank
  omega

omit [FiniteDimensional K V] in
/-- The full §5 distance proposition under the paper's regular
restriction (i) and one-dimensional radical bound (ii). -/
theorem intrinsic_distance (B : V→ₗ[K] V→ₗ[K] W) (b : Basis I K V)
    (s : ∀ x y,B x y=B y x) (reg : Regular B) (thin : Thin B)
    (dim : finrank K V+1=finrank K W) (big : 4≤finrank K W) :
    ∃ (q : W) (E : Dual K W ≃ Finset (Option I)),
      (∀ c i, Syndrome.atBit (E c) (some i)=c (table B b i i)) ∧
      (∀ c, Syndrome.atBit (E c) none=c q) ∧
      let D := fun X => (pencil (table B b) (E.symm X)).det
      let r := 2*((finrank K W-1)/2)+2
      (∃ g, Syndrome.ReedMuller g ∧ Syndrome.hamming D g=r) ∧
        ∀ g, Syndrome.ReedMuller g → r≤Syndrome.hamming D g := by
  let f := diagonal B s
  have inj : Injective f := diag_inj s reg
  obtain ⟨z,nz,ann,uni⟩ := normal_of_map f inj dim
  have zz (i : I) : z (table B b i i)=0 := (ann _).mpr ⟨b i,rfl⟩
  have u (c : Dual K W) (hc : ∀ i, c (table B b i i)=0) : c=0 ∨ c=z := by
    have cf : c.comp f=0 := b.ext hc
    exact uni c (fun x => LinearMap.congr_fun cf x)
  have o (d : I→K) : ∃ c : Dual K W, ∀ i, c (table B b i i)=d i := by
    obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    refine ⟨(b.constr K d).comp l,fun i => ?_⟩
    change (b.constr K d) (l (f (b i)))=_
    rw [show l (f (b i))=b i from LinearMap.congr_fun hl (b i),Basis.constr_basis]
  obtain ⟨q,qz⟩ := hit z nz
  have d : finrank K W=Fintype.card I+1 := by rw [←dim,finrank_eq_card_basis b]
  exact ⟨q,dualCoordinates z q qz zz u o,
    fun _ _ => Syndrome.fromPoint_atBit _ _,fun _ => Syndrome.fromPoint_atBit _ _,
    determinant_distance (fun i j => s _ _) d big z q qz zz u o
    (thin_rank B b z nz s thin)⟩


/-- In particular the distance result applies to the hyperplane
restriction of the original square multiplication tensor. -/
theorem restricted_distance (B : V→ₗ[K] V→ₗ[K] W)
    (same : finrank K V=finrank K W) (big : 4≤finrank K W)
    (s : ∀ x y,B x y=B y x) (reg : Regular B)
    (U : Submodule K V) (cod : finrank K U+1=finrank K V) (b : Basis I K U) :
    ∃ (q : W) (E : Dual K W ≃ Finset (Option I)),
      (∀ c i, Syndrome.atBit (E c) (some i)=c (table (restrict B U) b i i)) ∧
      (∀ c, Syndrome.atBit (E c) none=c q) ∧
      let D := fun X => (pencil (table (restrict B U) b) (E.symm X)).det
      let r := 2*((finrank K W-1)/2)+2
      (∃ g, Syndrome.ReedMuller g ∧ Syndrome.hamming D g=r) ∧
        ∀ g, Syndrome.ReedMuller g → r≤Syndrome.hamming D g :=
  intrinsic_distance (restrict B U) b (fun x y => s x y)
    (restricted_regular reg U) (restricted_thin reg same U cod) (cod.trans same) big

end Intrinsic

end BinaryHyperplanes.ExactDistance
