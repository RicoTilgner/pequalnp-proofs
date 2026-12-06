import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_025_aux
noncomputable section
abbrev SquareMatrix (ι R : Type*) := Matrix ι ι R
abbrev PlanePoly (R : Type*) [CommSemiring R] := MvPolynomial (Fin 2) R
open Function (Injective Surjective Bijective curry uncurry)
open Algebra (FiniteType lmul trdeg IsSeparable IsAlgebraic ofId)
open Module (Basis Dual IsTorsionFree finrank length_le_of_surjective length_eq_finrank finrank_fintype_fun_eq_card finrank_eq_card_basis)
open Fintype (card card_fin card_congr card_prod card_sum card_subtype_compl equivFinOfCardEq prod_sum_type sum_sum_type sum_prod_type)
open Finset (univ mul_sum sum_mul mem_univ sum_congr sum_eq_single prod_congr sum_add_distrib prod_eq_zero mem_erase sum_eq_zero sum_const_zero prod_mul_distrib card_univ)
open Set (range mem_range_self mem_singleton_iff finite_range mem_insert_iff image_insert_eq image_singleton range_comp)
open IsScalarTower (toAlgHom algebraMap_apply of_algebraMap_eq of_algebraMap_eq' algebraMap_eq)
open IntermediateField (adjoin_map fg_top_iff fieldRange_val)
open AdjoinRoot (root mk_eq_zero powerBasisAux' mkₐ aeval_eq_of_algebra modByMonicHom powerBasis' algEquivOfEq_root aeval_eq)
open LinearMap (ker toMatrix toSpanSingleton ker_eq_bot ker_eq_bot' toMatrix_apply)
open Ideal (span subset_span map_span mem_span_singleton span_le)
open Matrix (trace mulVec scalar diagonal diagonal_apply diag_apply permanent trace_sub trace_add mvPolynomialX fromBlocks)
open Finsupp (weight single_eq_of_ne prod_fintype equivFunOnFinite finsetSum_apply degree_eq_weight_one)
open MvPolynomial (basisMonomials trdeg_of_isDomain uniqueAlgEquiv)

namespace Geometry

section
namespace Multigraded
open MvPolynomial
variable {K σ G : Type*} [Field K] [AddCommGroup G]
variable (w : σ → G)
abbrev Piece (d : G) := weightedHomogeneousSubmodule K w d
lemma project_mul {a : MvPolynomial σ K} {e : G}
    (ha : a.IsWeightedHomogeneous w e) (g : MvPolynomial σ K) (d : G) :
    weightedHomogeneousComponent w d (a * g) =
      a * weightedHomogeneousComponent w (d-e) g := by
  classical
  ext z
  simp only [coeff_weightedHomogeneousComponent, coeff_mul]
  have hi : (if weight w z = d then
      ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal z, a.coeff xy.1 * g.coeff xy.2 else 0) =
      ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal z,
        if weight w z = d then a.coeff xy.1 * g.coeff xy.2 else 0 := by
    rw [Finset.sum_ite_irrel]
    simp
  rw [hi]
  apply sum_congr rfl
  rintro ⟨x,y⟩ hxy
  have hsum : x+y=z := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  by_cases hx : a.coeff x = 0
  · simp [hx]
  · have hwe : weight w x = e := ha hx
    have hcond : weight w z = d ↔ weight w y = d-e := by
      rw [← hsum, map_add, hwe]
      rw [eq_sub_iff_add_eq, add_comm]
    simp only [hcond]
    split_ifs <;> simp
def mulPiece {a : MvPolynomial σ K} {e : G}
    (ha : a.IsWeightedHomogeneous w e) (d : G) :
    Piece (K := K) w (d-e) →ₗ[K] Piece (K := K) w d :=
  ((LinearMap.mulLeft K a).comp (Piece (K := K) w (d-e)).subtype).codRestrict _
    (fun p => by
      change IsWeightedHomogeneous w (a * p.val) d
      simpa only [add_sub_cancel] using ha.mul p.property)
end Multigraded
end

section
namespace SliceParameters
open MvPolynomial
lemma homogeneous_aeval_scale {K L σ : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {f : MvPolynomial σ K} {r : ℕ} (hf : f.IsHomogeneous r)
    (a : L) (x : σ → L) :
    aeval (fun i => a * x i) f = a^r * aeval x f := by
  classical
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  simp only [map_sum, aeval_monomial, mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [hf.degree_eq_sum_deg_support hs]
  simp only [Finsupp.prod, mul_pow, prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring
end SliceParameters
namespace SliceParameters
open MvPolynomial
lemma variable_power_certificate {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Finite σ] (I : Ideal (MvPolynomial σ K))
    (hz : ∀ y ∈ zeroLocus L I, y = 0) (j : σ) :
    ∃ n : ℕ, (X j : MvPolynomial σ K)^n ∈ I := by
  have hx : (X j : MvPolynomial σ K) ∈ vanishingIdeal K (zeroLocus L I) := by
    intro y hy
    rw [hz y hy]
    simp
  rw [vanishingIdeal_zeroLocus_eq_radical] at hx
  exact hx
lemma monomial_mem_of_variable_powers {K σ : Type*} [CommSemiring K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (N : σ → ℕ)
    (hN : ∀ j, (X j : MvPolynomial σ K)^(N j) ∈ I)
    (s : σ →₀ ℕ) (c : K) (hs : (∑ j, N j) < s.degree) : monomial s c ∈ I := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, N j ≤ s j := by
    by_contra h
    have hle (j : σ) : s j ≤ N j := le_of_lt (not_le.mp (not_exists.mp h j))
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ univ) => hle j)
    have hd : s.degree = ∑ j, s j := by
      exact Finsupp.sum_fintype s (fun _ n => n) (fun _ => rfl)
    rw [hd] at hs
    exact (not_le_of_gt hs) hh
  have he : Finsupp.single j (N j) + (s - Finsupp.single j (N j)) = s :=
    (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hj))
  rw [← he, monomial_single_add]
  exact I.mul_mem_right _ (hN j)
theorem homogeneous_piece_certificate {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Fintype σ] (I : Ideal (MvPolynomial σ K))
    (hz : ∀ y ∈ zeroLocus L I, y = 0) :
    ∃ D : ℕ, ∀ f : MvPolynomial σ K, f.IsHomogeneous D → f ∈ I := by
  classical
  choose N hN using variable_power_certificate I hz
  refine ⟨(∑ j, N j)+1, ?_⟩
  intro f hf
  rw [← f.support_sum_monomial_coeff]
  apply I.sum_mem
  intro s hs
  apply monomial_mem_of_variable_powers I N hN
  have hd : s.degree = (∑ j, N j)+1 := by
    rw [degree_eq_weight_one]
    exact hf (mem_support_iff.mp hs)
  omega
end SliceParameters
namespace SliceParameters
open MvPolynomial
abbrev DegreeIndex (σ : Type*) (d : ℤ) := {s : σ →₀ ℕ // (s.degree : ℤ) = d}
instance degreeIndex_finite {σ : Type*} [Finite σ] (d : ℤ) : Finite (DegreeIndex σ d) := by
  apply @Set.Finite.to_subtype (σ →₀ ℕ) {s | (s.degree : ℤ) = d}
  apply (Finsupp.finite_of_degree_le d.toNat).subset
  intro s hs
  change s.degree ≤ d.toNat
  rw [← hs]
  simp
instance degreeIndex_fintype {σ : Type*} [Finite σ] (d : ℤ) :
    Fintype (DegreeIndex σ d) := Fintype.ofFinite _
lemma intWeight_degree {σ : Type*} (s : σ →₀ ℕ) :
    weight (fun _ : σ => (1 : ℤ)) s = (s.degree : ℤ) := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
lemma homogeneous_intWeight {K σ : Type*} [CommSemiring K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    f.IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) d := by
  intro s hs
  rw [intWeight_degree]
  have h : s.degree = d := by
    rw [degree_eq_weight_one]
    exact hf hs
  rw [h]
lemma intWeight_homogeneous {K σ : Type*} [CommSemiring K]
    {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) d) :
    f.IsHomogeneous d := by
  intro s hs
  change weight (fun _ : σ => (1 : ℕ)) s = d
  rw [← degree_eq_weight_one]
  exact_mod_cast (intWeight_degree s ▸ hf hs)
lemma homogeneous_sum_degree {K σ : Type*} [CommSemiring K] [Finite σ]
    {f : MvPolynomial σ K} {d : ℤ}
    (hf : f.IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) d) :
    f = ∑ s : DegreeIndex σ d, monomial s.val (f.coeff s.val) := by
  classical
  ext t
  rw [coeff_sum]
  by_cases ht : (t.degree : ℤ) = d
  · rw [sum_eq_single (⟨t,ht⟩ : DegreeIndex σ d)]
    · simp
    · intro s _ hs
      have he : s.val ≠ t := fun h => hs (Subtype.ext h)
      simp [coeff_monomial, he]
    · simp
  · have hz : f.coeff t = 0 := by
      by_contra hn
      exact ht (intWeight_degree t ▸ hf hn)
    rw [hz]
    symm
    apply sum_eq_zero
    intro s _
    have he : s.val ≠ t := fun h => ht (h ▸ s.property)
    simp [coeff_monomial, he]
lemma coeff_sum_degree {K σ : Type*} [CommSemiring K] [Finite σ]
    (d : ℤ) (b : DegreeIndex σ d → K) (s : DegreeIndex σ d) :
    (∑ t : DegreeIndex σ d, monomial t.val (b t)).coeff s.val = b s := by
  classical
  rw [coeff_sum, sum_eq_single s]
  · simp
  · intro t _ ht
    have he : t.val ≠ s.val := fun h => ht (Subtype.ext h)
    simp [coeff_monomial, he]
  · simp
lemma sum_degree_homogeneous {K σ : Type*} [CommSemiring K] [Finite σ]
    (d : ℤ) (b : DegreeIndex σ d → K) :
    (∑ t : DegreeIndex σ d, monomial t.val (b t)).IsWeightedHomogeneous
      (fun _ : σ => (1 : ℤ)) d := by
  apply IsWeightedHomogeneous.sum
  intro t _
  exact isWeightedHomogeneous_monomial _ _ _ ((intWeight_degree t.val).trans t.property)
lemma homogeneous_ext_degree {K σ : Type*} [CommSemiring K] [Finite σ]
    {f g : MvPolynomial σ K} {d : ℤ}
    (hf : f.IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) d)
    (hg : g.IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) d)
    (h : ∀ s : DegreeIndex σ d, f.coeff s.val = g.coeff s.val) : f = g := by
  rw [homogeneous_sum_degree hf, homogeneous_sum_degree hg]
  exact sum_congr rfl (fun s _ => congrArg (monomial s.val) (h s))
end SliceParameters
namespace SliceParameters
open MvPolynomial
section Matrix
variable {K σ ι : Type*} [CommRing K] [Finite σ] [Fintype ι]
def macaulayMatrix (e : ι → ℤ) (F : ι → MvPolynomial σ K) (D : ℤ) :
    Matrix (DegreeIndex σ D) (Σ i : ι, DegreeIndex σ (D-e i)) K :=
  fun s t => (F t.1 * monomial t.2.val 1).coeff s.val
def macaulayCombination (e : ι → ℤ) (F : ι → MvPolynomial σ K) (D : ℤ)
    (b : (Σ i : ι, DegreeIndex σ (D-e i)) → K) : MvPolynomial σ K :=
  ∑ t, b t • (F t.1 * monomial t.2.val 1)
lemma coeff_macaulayCombination (e : ι → ℤ) (F : ι → MvPolynomial σ K) (D : ℤ)
    (b : (Σ i : ι, DegreeIndex σ (D-e i)) → K) (s : DegreeIndex σ D) :
    (macaulayCombination e F D b).coeff s.val = (macaulayMatrix e F D).mulVec b s := by
  classical
  simp only [macaulayCombination, coeff_sum, coeff_smul, smul_eq_mul,
    macaulayMatrix, mulVec, dotProduct, mul_comm]
lemma macaulayCombination_mem (e : ι → ℤ) (F : ι → MvPolynomial σ K) (D : ℤ)
    (b : (Σ i : ι, DegreeIndex σ (D-e i)) → K) :
    macaulayCombination e F D b ∈ span (range F) := by
  apply Ideal.sum_mem
  intro t _
  exact Submodule.smul_mem ((span (range F)).restrictScalars K) _
    (Ideal.mul_mem_right _ _ Ideal.mem_span_range_self)
lemma macaulayCombination_homogeneous (e : ι → ℤ) (F : ι → MvPolynomial σ K)
    (hF : ∀ i, (F i).IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) (e i)) (D : ℤ)
    (b : (Σ i : ι, DegreeIndex σ (D-e i)) → K) :
    (macaulayCombination e F D b).IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) D := by
  apply IsWeightedHomogeneous.sum
  intro t _
  apply (weightedHomogeneousSubmodule K (fun _ : σ => (1 : ℤ)) D).smul_mem
  have hm : (monomial t.2.val (1 : K)).IsWeightedHomogeneous
      (fun _ : σ => (1 : ℤ)) (D-e t.1) :=
    isWeightedHomogeneous_monomial _ _ _ ((intWeight_degree t.2.val).trans t.2.property)
  rw [mem_weightedHomogeneousSubmodule]
  simpa only [add_sub_cancel] using (hF t.1).mul hm
omit [Finite σ] [Fintype ι] in
lemma macaulayMatrix_map {L : Type*} [CommRing L] (φ : K →+* L)
    (e : ι → ℤ) (F : ι → MvPolynomial σ K) (D : ℤ) :
    macaulayMatrix e (fun i => map φ (F i)) D = (macaulayMatrix e F D).map φ := by
  classical
  ext s t
  change (map φ (F t.1) * monomial t.2.val 1).coeff s.val =
    φ ((F t.1 * monomial t.2.val 1).coeff s.val)
  rw [← coeff_map, map_mul, map_monomial, φ.map_one]
end Matrix
section Surjectivity
variable {K σ ι : Type*} [Field K] [Finite σ] [Fintype ι]
theorem macaulay_surjective_iff (e : ι → ℤ) (F : ι → MvPolynomial σ K)
    (hF : ∀ i, (F i).IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) (e i)) (D : ℤ) :
    Surjective (macaulayMatrix e F D).mulVec ↔
      ∀ f : MvPolynomial σ K,
        f.IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) D →
          f ∈ span (range F) := by
  classical
  constructor
  · intro hs f hf
    obtain ⟨b,hb⟩ := hs (fun s => f.coeff s.val)
    have he : macaulayCombination e F D b = f := by
      apply homogeneous_ext_degree (macaulayCombination_homogeneous e F hF D b) hf
      intro s
      rw [coeff_macaulayCombination, hb]
    rw [← he]
    exact macaulayCombination_mem e F D b
  · intro hs b
    let f := ∑ t : DegreeIndex σ D, monomial t.val (b t)
    have hf : f.IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) D :=
      sum_degree_homogeneous D b
    obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hs f hf)
    let g' := fun i => weightedHomogeneousComponent (fun _ : σ => (1 : ℤ)) (D-e i) (g i)
    have hg'h (i : ι) : (g' i).IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) (D-e i) :=
      weightedHomogeneousComponent_mem _ _ _
    have he : ∑ i, F i * g' i = f := by
      simp_rw [g', ← Geometry.Multigraded.project_mul _ (hF _)]
      rw [← map_sum]
      simp_rw [mul_comm (F _) _]
      rw [hg, weightedHomogeneousComponent_eq_self hf]
    let c : (Σ i : ι, DegreeIndex σ (D-e i)) → K := fun t => (g' t.1).coeff t.2.val
    have hc : macaulayCombination e F D c = f := by
      rw [macaulayCombination, Fintype.sum_sigma]
      rw [← he]
      apply sum_congr rfl
      intro i _
      rw [homogeneous_sum_degree (hg'h i), mul_sum]
      apply sum_congr rfl
      intro s _
      change (g' i).coeff s.val • (F i * monomial s.val 1) =
        F i * monomial s.val ((g' i).coeff s.val)
      rw [← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one]
    refine ⟨c, ?_⟩
    ext s
    rw [← coeff_macaulayCombination, hc]
    exact coeff_sum_degree D b s
end Surjectivity
end SliceParameters
end

section
namespace SliceParameters
open MvPolynomial
lemma exists_matrix_right_inverse {K α β : Type*} [Field K] [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β K) (hA : Surjective A.mulVec) :
    ∃ B : Matrix β α K, A * B = 1 := by
  classical
  choose b hb using fun i : α => hA (Pi.single i 1)
  refine ⟨fun j i => b i j, ?_⟩
  ext i j
  change (A.mulVec (b j)) i = (1 : Matrix α α K) i j
  rw [hb]
  simp [Matrix.one_apply, Pi.single_apply]
theorem integer_polynomial_rank_transfer {K L σ α β : Type*}
    [Field K] [Field L] [CharZero L] [Infinite L] [Fintype α] [Fintype β]
    (P : Matrix α β (MvPolynomial σ ℤ)) (x : σ → K)
    (hP : Surjective (P.map (eval₂Hom (Int.castRingHom K) x)).mulVec) :
    ∃ y : σ → L,
      Surjective (P.map (eval₂Hom (Int.castRingHom L) y)).mulVec := by
  classical
  let τ := σ ⊕ (β × α)
  let A : Matrix α β (MvPolynomial τ ℤ) := P.map (rename Sum.inl)
  let B : Matrix β α (MvPolynomial τ ℤ) := fun i j => X (Sum.inr (i,j))
  let p : MvPolynomial τ ℤ := (A*B).det
  obtain ⟨b,hb⟩ := exists_matrix_right_inverse _ hP
  let z : τ → K := Sum.elim x (fun ij => b ij.1 ij.2)
  let φ : MvPolynomial τ ℤ →+* K := eval₂Hom (Int.castRingHom K) z
  have hA : A.map φ = P.map (eval₂Hom (Int.castRingHom K) x) := by
    ext i j
    simp [A, φ, z, Matrix.map_apply, eval₂_rename, Function.comp_def]
  have hB : B.map φ = b := by
    ext i j
    change φ (X (Sum.inr (i,j))) = b i j
    exact eval₂_X _ _ _
  have hp : φ p = 1 := by
    rw [show φ p = (φ.mapMatrix (A*B)).det from RingHom.map_det φ (A*B)]
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, hA, hB, hb]
    exact Matrix.det_one
  have hpn : p ≠ 0 := by
    intro h
    have : (0 : K) = 1 := by simpa only [h, map_zero] using hp
    exact zero_ne_one this
  let pL : MvPolynomial τ L := map (Int.castRingHom L) p
  have hpLn : pL ≠ 0 := by
    simpa only [map_zero] using
      (MvPolynomial.map_injective (Int.castRingHom L) Int.cast_injective).ne hpn
  obtain ⟨w,hw⟩ : ∃ w : τ → L, eval w pL ≠ 0 := by
    by_contra h
    apply hpLn
    apply MvPolynomial.funext
    intro w
    simp only [map_zero]
    exact not_not.mp (not_exists.mp h w)
  let ψ : MvPolynomial τ ℤ →+* L := eval₂Hom (Int.castRingHom L) w
  have hψ : ψ p ≠ 0 := by
    simpa only [pL, eval_map, ψ, coe_eval₂Hom] using hw
  have hu : IsUnit ((A*B).map ψ) := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hψ
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  refine ⟨fun i => w (Sum.inl i), ?_⟩
  have hAL : A.map ψ = P.map (eval₂Hom (Int.castRingHom L) (fun i => w (Sum.inl i))) := by
    ext i j
    simp [A, ψ, Matrix.map_apply, eval₂_rename, Function.comp_def]
  intro v
  obtain ⟨t,ht⟩ := hs v
  refine ⟨(B.map ψ).mulVec t, ?_⟩
  rw [← hAL, Matrix.mulVec_mulVec]
  simpa only [Matrix.map_mul] using ht
end SliceParameters
end

section
section
open Filter
open scoped Topology
abbrev Variables (m : ℕ) := Fin m × Fin m
abbrev Poly (σ : Type*) := MvPolynomial σ ℂ
end
end

section
namespace Selector
open MvPolynomial
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
def allOnes (V : Type*) [Fintype V] : V →₀ ℕ :=
  equivFunOnFinite.symm (fun _ => 1)
@[simp] theorem allOnes_apply {V : Type*} [Fintype V] (i : V) : allOnes V i = 1 := rfl
end Selector
namespace Selector
open MvPolynomial
variable {I J R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
 theorem coeff_separate_univariate (p : I → Polynomial R) (d : I →₀ ℕ) :
    (∏ i, Polynomial.eval₂ C (X i) (p i) : MvPolynomial I R).coeff d =
      ∏ i, (p i).coeff (d i) := by
  classical
  have hexp (i : I) : Polynomial.eval₂ C (X i) (p i) =
      ∑ k ∈ (p i).support, C ((p i).coeff k) * X i ^ k := by
    conv_lhs => rw [Polynomial.as_sum_support (p i)]
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  simp_rw [hexp]
  rw [Finset.prod_univ_sum, coeff_sum]
  simp_rw [prod_mul_distrib, ← map_prod, coeff_C_mul, coeff_prod_X_pow]
  have heq (k : I → ℕ) : d = Finsupp.indicator univ (fun i _ => k i) ↔ k = d := by
    simp only [Finsupp.ext_iff, Finsupp.indicator_of_mem (mem_univ _),
      funext_iff, eq_comm]
  simp_rw [heq]
  rw [sum_eq_single (fun i => d i)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hd
    have hnot : ¬ ∀ i, d i ∈ (p i).support := by
      simpa only [Fintype.mem_piFinset] using hd
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    simp only [Polynomial.mem_support_iff, not_not] at hi
    simp only [ite_true, mul_one]
    apply prod_eq_zero (mem_univ i)
    exact hi
 theorem coeff_one_edge_factors (s : Finset J) (a : J → R) :
    (∏ j ∈ s, (1 + Polynomial.C (a j) * Polynomial.X)).coeff 1 = ∑ j ∈ s, a j := by
  classical
  have hzero (t : Finset J) :
      (∏ j ∈ t, (1 + Polynomial.C (a j) * Polynomial.X)).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_prod]
    simp [Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_one, Polynomial.coeff_X]
  induction s using Finset.induction_on with
  | empty => norm_num [Polynomial.coeff_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, add_mul, one_mul,
      Polynomial.coeff_add, mul_assoc, mul_comm Polynomial.X,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, hzero, ih, mul_one]
    exact add_comm _ _
 theorem coeff_row_edge_product [Fintype J] (a : I → J → R) :
    (∏ i, ∏ j, (1 + C (a i j) * X i) : MvPolynomial I R).coeff
        (equivFunOnFinite.symm (fun _ => 1)) =
      ∏ i, ∑ j, a i j := by
  classical
  let p : I → Polynomial R := fun i => ∏ j, (1 + Polynomial.C (a i j) * Polynomial.X)
  have hp (i : I) : Polynomial.eval₂ C (X i) (p i) = ∏ j, (1 + C (a i j) * X i) := by
    simp only [p, Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [← show (∏ i, Polynomial.eval₂ C (X i) (p i)) =
      (∏ i, ∏ j, (1 + C (a i j) * X i)) from prod_congr rfl (fun i _ => hp i),
      coeff_separate_univariate]
  apply prod_congr rfl
  intro i _
  exact coeff_one_edge_factors univ (a i)
end Selector
namespace Selector
open MvPolynomial
variable {A B R : Type*} [CommSemiring R]
 theorem sumRingEquiv_monomial (d : A →₀ ℕ) (e : B →₀ ℕ) (r : R) :
    sumRingEquiv R A B (monomial (d.sumElim e) r) = monomial d (monomial e r) := by
  simp [sumRingEquiv, monomial]
 theorem coeff_nested (p : MvPolynomial (A ⊕ B) R) (d : A →₀ ℕ) (e : B →₀ ℕ) :
    p.coeff (d.sumElim e) = ((sumRingEquiv R A B p).coeff d).coeff e := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq]
  | monomial f r =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective f
    have hab : Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) = a.sumElim b := by
      ext x; cases x <;> rfl
    rw [hab, sumRingEquiv_monomial]
    simp only [coeff_monomial]
    have habde : a.sumElim b = d.sumElim e ↔ a = d ∧ b = e := by
      constructor
      · intro h; constructor
        · ext x; exact congrArg (fun f => f (Sum.inl x)) h
        · ext x; exact congrArg (fun f => f (Sum.inr x)) h
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [habde]
    by_cases ha : a = d <;> by_cases hb : b = e <;> simp [ha, hb]
end Selector
namespace Selector
open MvPolynomial
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
open Finset in
theorem row_product_permanent {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
    (M : Matrix I I R) : (∏ i, ∑ j, C (M i j)*X j).coeff (allOnes I) = M.permanent := by
  classical
  let degreeOf (f : I → I) : I →₀ ℕ := ∑ i, Finsupp.single (f i) 1
  have good (f : I → I) : degreeOf f = allOnes I ↔ Bijective f := by
    constructor
    · intro h
      apply (Finite.surjective_iff_bijective).mp
      intro j
      by_contra! hj
      have hh := DFunLike.congr_fun h j
      simp [degreeOf,finsetSum_apply,Finsupp.single_apply,hj] at hh
    · intro h
      let e := Equiv.ofBijective f h
      have he := e.sum_comp (fun j : I => Finsupp.single j (1:ℕ))
      change (∑ i, Finsupp.single (f i) 1) = _ at he
      rw [show degreeOf f = _ from he]
      ext i
      simp [finsetSum_apply,Finsupp.single_apply]
  let perms := univ.image (fun e : Equiv.Perm I => (e : I → I))
  have eqPerms : filter (fun f : I → I => degreeOf f = allOnes I) univ = perms := by
    ext f
    simp only [mem_filter,mem_univ,true_and,perms,mem_image,good]
    exact ⟨fun hf => ⟨Equiv.ofBijective f hf,rfl⟩,fun ⟨e,h⟩ => h ▸ e.bijective⟩
  rw [Fintype.prod_sum,coeff_sum]
  simp_rw [C_mul_X_eq_monomial,← monomial_sum_prod,coeff_monomial]
  change (∑ f : I → I, if degreeOf f = allOnes I then ∏ i, M i (f i) else 0) = _
  rw [← sum_filter,eqPerms,show perms = _ from rfl,sum_image]
  · exact Matrix.permanent_transpose M
  · intro e _ f _ hef
    exact Equiv.ext (congrFun hef)

end Selector
end

section
namespace Selector
open MvPolynomial
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
def countIndex (q : ℕ) : Fin 2 →₀ ℕ :=
  equivFunOnFinite.symm (fun _ => q)
def diagonalCoefficient (M : Matrix I I R) (θ : I → R) (q : ℕ) : R :=
  ((Matrix.of fun i j => C (M i j) : Matrix I I (PlanePoly R)) +
    (diagonal (fun i => X (0 : Fin 2) + C (θ i)*X 1) : Matrix I I (PlanePoly R))).permanent.coeff
    (countIndex q)
end Selector
end

section
namespace Selector
open MvPolynomial
variable {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [CommSemiring R]
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
 theorem rename_inner (p : MvPolynomial A R) :
    sumRingEquiv R A B (rename Sum.inl p) = map C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
 theorem rename_outer (p : MvPolynomial B R) :
    sumRingEquiv R A B (rename Sum.inr p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]
 theorem permanent_block_diagonal (P : Matrix A A R) (Q : Matrix B B R) :
    (fromBlocks P 0 0 Q).permanent = P.permanent * Q.permanent := by
  rw [← row_product_permanent]
  have hp : (∏ i, ∑ j, C (fromBlocks P 0 0 Q i j) * X j) =
      rename Sum.inl (∏ i, ∑ j, C (P i j)*X j) *
      rename Sum.inr (∏ i, ∑ j, C (Q i j)*X j) := by
    simp [prod_sum_type, sum_sum_type, fromBlocks]
  rw [hp]
  have hones : allOnes (A ⊕ B) = (allOnes A).sumElim (allOnes B) := by
    ext i; cases i <;> rfl
  rw [hones, coeff_nested, map_mul, rename_inner, rename_outer, mul_comm, coeff_C_mul,
    coeff_map, mul_comm, coeff_C_mul, row_product_permanent, row_product_permanent]
 theorem permanent_reindex_equiv (P : Matrix A A R) (e : B ≃ A) :
    (P.submatrix e e).permanent = P.permanent := by
  classical
  unfold permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ ?_
  intro σ
  simpa only [Matrix.submatrix_apply, Equiv.permCongr_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply] using
    (e.prod_comp (fun i => P ((Equiv.permCongr e σ) i) i))
end Selector
section
open MvPolynomial
def coefficientPolynomial (k q : ℕ) (θ : Fin k → ℂ) : Poly (Variables k) :=
  Selector.diagonalCoefficient (Matrix.of fun i j => X (i,j)) (fun i => C (θ i)) q
end
end

section
namespace Selector
open MvPolynomial
variable {A B R : Type*} [Fintype A] [Fintype B] [CommSemiring R]
 theorem weight_one_sumElim (d : A →₀ ℕ) (e : B →₀ ℕ) :
    weight (1 : A ⊕ B → ℕ) (d.sumElim e) =
      weight (1 : A → ℕ) d + weight (1 : B → ℕ) e := by
  simp only [Finsupp.weight_eq_sum, Pi.one_apply, smul_eq_mul, mul_one,
    sum_sum_type, Finsupp.sumElim_inl, Finsupp.sumElim_inr]
 theorem homogeneous_coefficient {p : MvPolynomial (A ⊕ B) R} {r : ℕ}
    (hp : p.IsHomogeneous r) (d : A →₀ ℕ) :
    ((sumRingEquiv R A B p).coeff d).IsHomogeneous
      (r - weight (1 : A → ℕ) d) := by
  intro e he
  rw [← coeff_nested] at he
  have hh := hp he
  rw [weight_one_sumElim] at hh
  omega
variable {I : Type*} [Fintype I] [DecidableEq I]
def universalHomogeneousPencil (θ : I → R) :
    Matrix I I (MvPolynomial (Fin 2 ⊕ (I × I)) R) :=
  Matrix.of fun i j => X (.inr (i,j)) +
    if i=j then X (.inl 0) + C (θ i)*X (.inl 1) else 0
 theorem universalHomogeneousPencil_permanent (θ : I → R) :
    (universalHomogeneousPencil θ).permanent.IsHomogeneous (card I) := by
  classical
  unfold permanent
  apply IsHomogeneous.sum
  intro σ _
  convert IsHomogeneous.prod univ
    (fun i => universalHomogeneousPencil θ (σ i) i) (fun _ => 1) ?_ using 1 <;> try simp
  intro i _
  apply IsHomogeneous.add (isHomogeneous_X _ _)
  split_ifs
  · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_zero _ _ _
 theorem coefficientPolynomial_homogeneous (θ : I → R) (q : ℕ) :
    (diagonalCoefficient (Matrix.of fun i j => (X (i,j) : MvPolynomial (I × I) R))
      (fun i => C (θ i)) q).IsHomogeneous (card I - 2*q) := by
  classical
  have hm : sumRingEquiv R (Fin 2) (I × I) (universalHomogeneousPencil θ).permanent =
      ((Matrix.of fun i j => C (X (i,j))) +
        diagonal (fun i => X (0 : Fin 2) + C (C (θ i))*X 1)).permanent := by
    unfold permanent
    simp only [map_sum, map_prod]
    apply sum_congr rfl
    intro σ _
    apply prod_congr rfl
    intro i _
    by_cases hi : σ i = i
    · simp [universalHomogeneousPencil, hi]
    · simp [universalHomogeneousPencil, hi]
  have hw : weight (1 : Fin 2 → ℕ) (countIndex q) = 2*q := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, countIndex]
  have h := homogeneous_coefficient (universalHomogeneousPencil_permanent θ) (countIndex q)
  rw [hm, hw] at h
  exact h
end Selector
namespace Selector
open MvPolynomial
lemma diagonalCoefficient_map {I R S : Type*} [Fintype I] [DecidableEq I]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (M : Matrix I I R) (θ : I → R) (q : ℕ) :
    φ (diagonalCoefficient M θ q) =
      diagonalCoefficient (fun i j => φ (M i j)) (fun i => φ (θ i)) q := by
  classical
  unfold diagonalCoefficient
  rw [← coeff_map]
  apply congrArg (fun polynomial : PlanePoly S => polynomial.coeff (countIndex q))
  unfold permanent
  simp only [map_sum,map_prod]
  apply sum_congr rfl
  intro π _
  apply prod_congr rfl
  intro i _
  simp only [Matrix.add_apply, Matrix.of_apply,diagonal_apply,map_add,map_C]
  split_ifs <;> simp
def integralCoefficientFamily (k q : ℕ) :
    MvPolynomial (Variables k) (MvPolynomial (Fin k) ℤ) :=
  diagonalCoefficient (Matrix.of fun i j => X (i,j)) (fun i => C (X i)) q
lemma integralCoefficientFamily_homogeneous (k q : ℕ) :
    (integralCoefficientFamily k q).IsHomogeneous (k-2*q) := by
  simpa only [integralCoefficientFamily,card_fin] using
    coefficientPolynomial_homogeneous (fun i : Fin k => (X i : MvPolynomial (Fin k) ℤ)) q
lemma integralCoefficientFamily_specialize {K : Type*} [CommRing K]
    (k q : ℕ) (θ : Fin k → K) :
    map (eval₂Hom (Int.castRingHom K) θ) (integralCoefficientFamily k q) =
      diagonalCoefficient (Matrix.of fun i j => (X (i,j) : MvPolynomial (Variables k) K))
        (fun i => C (θ i)) q := by
  unfold integralCoefficientFamily
  rw [diagonalCoefficient_map]
  simp only [Matrix.of_apply,map_X,map_C,eval₂Hom_X']
  rfl
lemma integralCoefficientFamily_complex (k q : ℕ) (θ : Fin k → ℂ) :
    map (eval₂Hom (Int.castRingHom ℂ) θ) (integralCoefficientFamily k q) =
      coefficientPolynomial k q θ := by
  exact integralCoefficientFamily_specialize k q θ
end Selector
namespace AlgebraicDimension
open Order
theorem krullDim_le_of_injective_integral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Injective f) (hi : f.IsIntegral) :
    ringKrullDim R ≤ ringKrullDim S := by
  let : Algebra R S := f.toAlgebra
  let : Algebra.IsIntegral R S := ⟨hi⟩
  change (⨆ l : LTSeries (PrimeSpectrum R), (l.length : WithBot ℕ∞)) ≤ _
  apply iSup_le
  intro l
  have h0 : (⊥ : Ideal S).comap (algebraMap R S) ≤ l.head.asIdeal := by
    rw [← RingHom.ker_eq_comap_bot]
    change RingHom.ker f ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]
    exact bot_le
  obtain ⟨P, _, hP, hPc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    l.head.asIdeal (⊥ : Ideal S) h0
  let : P.IsPrime := hP
  let : P.LiesOver l.head.asIdeal := ⟨hPc.symm⟩
  obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  exact le_krullDim_iff.mpr ⟨L, hlen⟩
universe u
theorem trdeg_le_of_krullDim_le {K A : Type u} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [FiniteType K A] (n : ℕ) (h : ringKrullDim A ≤ n) :
    trdeg K A ≤ (n : Cardinal) := by
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let R := MvPolynomial (Fin s) K
  let : Algebra R A := g.toRingHom.toAlgebra
  let : IsScalarTower K R A := of_algebraMap_eq fun k => (g.commutes k).symm
  let : Algebra.IsIntegral R A := ⟨hint⟩
  have hs : s ≤ n := by
    have hd := (krullDim_le_of_injective_integral g.toRingHom hg hint).trans h
    simpa using hd
  let : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  have ht : trdeg K A = s := by
    rw [← trdeg_add_eq K R (A := A), trdeg_eq_zero (R := R), add_zero]
    simp [R]
  rw [ht]
  exact_mod_cast hs
theorem field_image_trdeg_le {K A L : Type u} [Field K] [CommRing A]
    [Field L] [Algebra K A] [Algebra K L] [FiniteType K A]
    (n : ℕ) (h : ringKrullDim A ≤ n) (f : A →ₐ[K] L) :
    trdeg K f.range ≤ (n : Cardinal) := by
  let : FiniteType K f.range := FiniteType.of_surjective
    f.rangeRestrict f.rangeRestrict_surjective
  have hd : ringKrullDim f.range ≤ ringKrullDim A :=
    ringKrullDim_le_of_surjective f.rangeRestrict.toRingHom f.rangeRestrict_surjective
  exact trdeg_le_of_krullDim_le n (hd.trans h)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem point_field_trdeg_le {K L : Type u} [Field K] [Field L] [Algebra K L]
    {v : ℕ} (I : Ideal (MvPolynomial (Fin v) K)) (n : ℕ)
    (h : ringKrullDim (MvPolynomial (Fin v) K ⧸ I) ≤ n)
    (x : Fin v → L) (hx : ∀ p ∈ I, MvPolynomial.aeval x p = 0) :
    trdeg K (IntermediateField.adjoin K (range x)) ≤ (n : Cardinal) := by
  let f := Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) hx
  have hr : f.range = Algebra.adjoin K (range x) := by
    rw [← MvPolynomial.aeval_range]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨Ideal.Quotient.mk I p, rfl⟩
  have ht := field_image_trdeg_le n h f
  rw [hr] at ht
  rw [← trdeg_add_eq K (Algebra.adjoin K (range x)),
    trdeg_eq_zero (R := Algebra.adjoin K (range x)), add_zero]
  exact ht
end AlgebraicDimension
namespace SliceParameters
universe u
open MvPolynomial
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
open scoped IntermediateField.algebraAdjoinAdjoin in
lemma field_adjoin_trdeg_le {κ : Type*} [Fintype κ] (x : κ → L) :
    trdeg K (IntermediateField.adjoin K (range x)) ≤
      (card κ : Cardinal) := by
  let A := Algebra.adjoin K (range x)
  let y : κ → A := fun i => ⟨x i, Algebra.subset_adjoin (mem_range_self i)⟩
  have htop : Algebra.adjoin K (range y) = ⊤ := by
    apply Subalgebra.map_injective (show Injective A.val from Subtype.val_injective)
    rw [AlgHom.map_adjoin, Algebra.map_top, A.range_val, ← range_comp]
    rfl
  let : IsAlgebraic (Algebra.adjoin K (range y)) A := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin K (range y) := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (R := Algebra.adjoin K (range y)) ⟨a, ha⟩
  have hA : trdeg K A ≤ (card κ : Cardinal) := by
    calc
      trdeg K A ≤ Cardinal.mk (range y) :=
        IsAlgebraic.trdeg_le_cardinalMk K (range y)
      _ ≤ card κ := by
        simpa using (Cardinal.mk_range_le_lift (f := y))
  rw [← trdeg_add_eq K A, trdeg_eq_zero (R := A), add_zero]
  exact hA
lemma add_parameters {κ : Type*} [Fintype κ] (F : IntermediateField K L)
    (n : ℕ) (hF : trdeg K F ≤ (n : Cardinal)) (z : κ → L) :
    ∃ E : IntermediateField K L,
      F ≤ E ∧ (∀ i, z i ∈ E) ∧
      trdeg K E ≤ (n + card κ : ℕ) := by
  let E := IntermediateField.adjoin F (range z)
  let : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).mpr
    (algebraMap F E).injective
  let : IsScalarTower K F E := of_algebraMap_eq fun _ => rfl
  refine ⟨E.restrictScalars K, ?_, ?_, ?_⟩
  · intro x hx
    exact E.algebraMap_mem ⟨x, hx⟩
  · intro i
    exact IntermediateField.subset_adjoin F _ (mem_range_self i)
  · change trdeg K E ≤ _
    rw [← trdeg_add_eq K F]
    exact (add_le_add hF (field_adjoin_trdeg_le (K := F) z)).trans_eq (by simp)
lemma independent_card_le {κ : Type*} [Fintype κ] (H : κ → L)
    (hH : AlgebraicIndependent K H) (F : IntermediateField K L)
    (hF : ∀ i, H i ∈ F) (n : ℕ) (ht : trdeg K F ≤ (n : Cardinal)) :
    card κ ≤ n := by
  let x : κ → F := fun i => ⟨H i, hF i⟩
  have hx : AlgebraicIndependent K x := hH.of_comp F.val
  have hc := hx.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr ht)
  simpa using hc
end SliceParameters
end

section
namespace SliceParameters
universe u
open MvPolynomial
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
lemma aeval_mem_field {v : ℕ} (F : IntermediateField K L)
    (x : Fin v → L) (hx : ∀ i, x i ∈ F) (p : MvPolynomial (Fin v) K) :
    aeval x p ∈ F := by
  have h : (aeval (R := K) x).range ≤ F.toSubalgebra := by
    rw [aeval_range, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hx i
  exact h ⟨p, rfl⟩
lemma pivot_mem {ι : Type*} [Fintype ι] (F : IntermediateField K L)
    (a b : ι → L) (j : ι) (ha : ∀ i, a i ∈ F) (hj : a j ≠ 0)
    (hb : ∀ i, i ≠ j → b i ∈ F) (hs : (∑ i, a i * b i) ∈ F) :
    b j ∈ F := by
  classical
  have he : (∑ i ∈ univ.erase j, a i * b i) ∈ F := by
    apply F.sum_mem
    intro i hi
    exact F.mul_mem (ha i) (hb i (mem_erase.mp hi).1)
  have hp : a j * b j ∈ F := by
    have hh := F.sub_mem hs he
    convert hh using 1
    symm
    exact sub_eq_of_eq_add (by
      simpa only [add_comm] using (Finset.sum_erase_add univ
        (fun i => a i * b i) (mem_univ j)).symm)
  simpa [mul_div_cancel_left₀, hj] using F.div_mem hp (ha j)
theorem normalized_avoidance {v d n : ℕ}
    (I : Ideal (MvPolynomial (Fin v) K))
    (hdim : ringKrullDim (MvPolynomial (Fin v) K ⧸ I) ≤ n)
    (hn : n + d < v)
    (H : Fin v × Fin (d+1) → L) (hH : AlgebraicIndependent K H)
    (x : Fin v → L) (y : Fin (d+1) → L) (j : Fin (d+1)) (hyj : y j = 1)
    (hxy : ∀ i, ∑ c, y c * H (i,c) = x i)
    (hx : ∀ p ∈ I, aeval x p = 0) : False := by
  classical
  let C := {c : Fin (d+1) // c ≠ j}
  let κ := C ⊕ (Fin v × C)
  let z : κ → L := Sum.elim (fun c => y c.val) (fun ic => H (ic.1,ic.2.val))
  let F := IntermediateField.adjoin K (range x)
  have hF : trdeg K F ≤ (n : Cardinal) :=
    AlgebraicDimension.point_field_trdeg_le I n hdim x hx
  obtain ⟨E, hFE, hz, ht⟩ := add_parameters F n hF z
  have hxE (i : Fin v) : x i ∈ E :=
    hFE (IntermediateField.subset_adjoin K _ (mem_range_self i))
  have hyE (c : Fin (d+1)) : y c ∈ E := by
    by_cases hc : c = j
    · rw [hc, hyj]
      exact E.one_mem
    · exact hz (Sum.inl ⟨c,hc⟩)
  have hHE (ic : Fin v × Fin (d+1)) : H ic ∈ E := by
    obtain ⟨i,c⟩ := ic
    by_cases hc : c = j
    · subst c
      apply pivot_mem E y (fun c => H (i,c)) j hyE
      · simp [hyj]
      · intro a ha
        exact hz (Sum.inr (i,⟨a,ha⟩))
      · rw [hxy]
        exact hxE i
    · exact hz (Sum.inr (i,⟨c,hc⟩))
  have hC : card C = d := by
    simp [C, card_subtype_compl]
  have hκ : card κ = d + v*d := by
    simp [κ, hC]
  have hc := independent_card_le H hH E hHE _ ht
  simp only [card_prod, card_fin, hκ] at hc
  nlinarith
end SliceParameters
namespace ParameterBounds
open Algebra MvPolynomial
universe u
variable {K A : Type u} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
theorem trdeg_lt_of_relation {n : ℕ} (x : Fin n → A)
    [IsAlgebraic (Algebra.adjoin K (range x)) A]
    (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) (hx : aeval x p = 0) :
    trdeg K A < (n : Cardinal) := by
  by_contra! ht
  have ht' : Cardinal.lift.{u} (Cardinal.mk (Fin n)) ≤
      Cardinal.lift.{0} (trdeg K A) := by simpa using ht
  have hi := (IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K x ht').1
  apply hp
  exact hi (by simpa using hx)
theorem adjoin_trdeg_lt_of_relation {n : ℕ} (x : Fin n → A)
    (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) (hx : aeval x p = 0) :
    trdeg K (Algebra.adjoin K (range x)) < (n : Cardinal) := by
  let B := Algebra.adjoin K (range x)
  let y : Fin n → B := fun i => ⟨x i, Algebra.subset_adjoin (mem_range_self i)⟩
  have htop : Algebra.adjoin K (range y) = ⊤ := by
    apply Subalgebra.map_injective (show Injective B.val from Subtype.val_injective)
    rw [AlgHom.map_adjoin, Algebra.map_top, B.range_val, ← range_comp]
    rfl
  let : IsAlgebraic (Algebra.adjoin K (range y)) B := by
    constructor
    intro b
    have hb : b ∈ Algebra.adjoin K (range y) := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (R := Algebra.adjoin K (range y)) ⟨b, hb⟩
  apply trdeg_lt_of_relation y p hp
  apply (show Injective B.val from Subtype.val_injective)
  rw [map_zero, MvPolynomial.comp_aeval_apply]
  exact hx
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem field_adjoin_trdeg_lt_of_relation {L : Type u} [Field L] [Algebra K L]
    {n : ℕ} (x : Fin n → L) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0)
    (hx : aeval x p = 0) :
    trdeg K (IntermediateField.adjoin K (range x)) < (n : Cardinal) := by
  rw [← trdeg_add_eq K (Algebra.adjoin K (range x)),
    trdeg_eq_zero (R := Algebra.adjoin K (range x)), add_zero]
  exact adjoin_trdeg_lt_of_relation x p hp hx
end ParameterBounds
namespace SliceParameters
universe u
open MvPolynomial
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
theorem normalized_tangency_impossible {v d : ℕ}
    (f : MvPolynomial (Fin (v+1)) K) (hf : f ≠ 0)
    (H : Fin (v+1) × Fin (d+1) → L) (hH : AlgebraicIndependent K H)
    (x : Fin (v+1) → L) (y : Fin (d+1) → L) (j : Fin (d+1)) (hyj : y j = 1)
    (hxy : ∀ i, ∑ c, y c * H (i,c) = x i)
    (hfx : aeval x f = 0)
    (i₀ : Fin (v+1)) (hp : aeval x (pderiv i₀ f) ≠ 0)
    (horth : ∀ c, ∑ i, aeval x (pderiv i f) * H (i,c) = 0) : False := by
  classical
  let C := {c : Fin (d+1) // c ≠ j}
  let R := {i : Fin (v+1) // i ≠ i₀}
  let κ := C ⊕ (R × C)
  let z : κ → L := Sum.elim (fun c => y c.val) (fun ic => H (ic.1.val,ic.2.val))
  let F := IntermediateField.adjoin K (range x)
  have hF : trdeg K F ≤ (v : Cardinal) := by
    apply Cardinal.lt_natCast_add_one_iff.mp
    simpa only [Nat.cast_add, Nat.cast_one] using
      ParameterBounds.field_adjoin_trdeg_lt_of_relation x f hf hfx
  obtain ⟨E, hFE, hz, ht⟩ := add_parameters F v hF z
  have hxE (i : Fin (v+1)) : x i ∈ E :=
    hFE (IntermediateField.subset_adjoin K _ (mem_range_self i))
  have hyE (c : Fin (d+1)) : y c ∈ E := by
    by_cases hc : c = j
    · rw [hc, hyj]
      exact E.one_mem
    · exact hz (Sum.inl ⟨c,hc⟩)
  have hpE (i : Fin (v+1)) : aeval x (pderiv i f) ∈ E :=
    aeval_mem_field E x hxE _
  have hHother (i : Fin (v+1)) (c : Fin (d+1)) (hc : c ≠ j) : H (i,c) ∈ E := by
    by_cases hi : i = i₀
    · subst i
      apply pivot_mem E (fun i => aeval x (pderiv i f)) (fun i => H (i,c)) i₀ hpE hp
      · intro a ha
        exact hz (Sum.inr (⟨a,ha⟩,⟨c,hc⟩))
      · rw [horth]
        exact E.zero_mem
    · exact hz (Sum.inr (⟨i,hi⟩,⟨c,hc⟩))
  have hHE (ic : Fin (v+1) × Fin (d+1)) : H ic ∈ E := by
    obtain ⟨i,c⟩ := ic
    by_cases hc : c = j
    · subst c
      apply pivot_mem E y (fun c => H (i,c)) j hyE
      · simp [hyj]
      · exact hHother i
      · rw [hxy]
        exact hxE i
    · exact hHother i c hc
  have hC : card C = d := by
    simp [C, card_subtype_compl]
  have hR : card R = v := by
    simp [R, card_subtype_compl]
  have hκ : card κ = d + v*d := by
    simp [κ, hC, hR]
  have hc := independent_card_le H hH E hHE _ ht
  simp only [card_prod, card_fin, hκ] at hc
  nlinarith
theorem generic_normalized_slice {v d n : ℕ}
    (f : MvPolynomial (Fin (v+1)) K) (hf : f ≠ 0)
    (hdim : ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      span (range (fun i => pderiv i f))) ≤ n)
    (hn : n + d < v+1)
    (H : Fin (v+1) × Fin (d+1) → L) (hH : AlgebraicIndependent K H)
    (y : Fin (d+1) → L) (j : Fin (d+1)) (hyj : y j = 1) :
    let x := fun i => ∑ c, y c * H (i,c)
    aeval x f = 0 → ¬ ∀ c, ∑ i, aeval x (pderiv i f) * H (i,c) = 0 := by
  intro x hf0 ho
  by_cases hp : ∀ i, aeval x (pderiv i f) = 0
  · apply normalized_avoidance (span (range (fun i => pderiv i f)))
      hdim hn H hH x y j hyj (fun _ => rfl)
    have hker : span (range (fun i => pderiv i f)) ≤
        RingHom.ker (aeval x) := by
      rw [span_le, Set.range_subset_iff]
      exact hp
    exact fun p h => hker h
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hp
    exact normalized_tangency_impossible f hf H hH x y j hyj (fun _ => rfl) hf0 i₀ hi₀ ho
end SliceParameters
namespace SliceParameters
universe u
open MvPolynomial
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
theorem generic_homogeneous_slice {v d n r : ℕ}
    (f : MvPolynomial (Fin (v+1)) K) (hf : f ≠ 0) (hhom : f.IsHomogeneous r)
    (hdim : ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      span (range (fun i => pderiv i f))) ≤ n)
    (hn : n + d < v+1)
    (H : Fin (v+1) × Fin (d+1) → L) (hH : AlgebraicIndependent K H)
    (y : Fin (d+1) → L)
    (hzero : aeval (fun i => ∑ c, y c * H (i,c)) f = 0)
    (htangent : ∀ c, ∑ i,
      aeval (fun i => ∑ c, y c * H (i,c)) (pderiv i f) * H (i,c) = 0) : y = 0 := by
  classical
  by_contra hy
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h
    apply hy
    ext j
    exact not_not.mp (not_exists.mp h j)
  let a := (y j)⁻¹
  let y' := fun c => a * y c
  have hj' : y' j = 1 := inv_mul_cancel₀ hj
  have hscale : (fun i => ∑ c, y' c * H (i,c)) =
      (fun i => a * (∑ c, y c * H (i,c))) := by
    ext i
    simp [y', mul_sum, mul_assoc]
  apply generic_normalized_slice f hf hdim hn H hH y' j hj'
  · rw [hscale, homogeneous_aeval_scale hhom, hzero, mul_zero]
  · intro c
    rw [hscale]
    simp_rw [homogeneous_aeval_scale hhom.pderiv, mul_assoc, ← mul_sum]
    rw [htangent c, mul_zero]
end SliceParameters
namespace SliceParameters
open MvPolynomial
variable {K α β : Type*} [CommRing K] [Fintype β]
def sectionForm (H : α × β → K) (i : α) : MvPolynomial β K :=
  ∑ c, C (H (i,c)) * X c
def linearSection (H : α × β → K) :
    MvPolynomial α K →ₐ[K] MvPolynomial β K := aeval (sectionForm H)
lemma sectionForm_homogeneous (H : α × β → K) (i : α) :
    (sectionForm H i).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro c _
  exact isHomogeneous_C_mul_X _ _
lemma linearSection_homogeneous (H : α × β → K) {f : MvPolynomial α K} {r : ℕ}
    (hf : f.IsHomogeneous r) : (linearSection H f).IsHomogeneous r := by
  simpa only [one_mul, linearSection] using hf.aeval (sectionForm H) (sectionForm_homogeneous H)
@[simp] lemma eval_sectionForm (H : α × β → K) (y : β → K) (i : α) :
    eval y (sectionForm H i) = ∑ c, y c * H (i,c) := by
  simp [sectionForm, mul_comm]
@[simp] lemma eval_linearSection (H : α × β → K) (y : β → K) (f : MvPolynomial α K) :
    eval y (linearSection H f) = eval (fun i => ∑ c, y c * H (i,c)) f := by
  have h : (eval y).comp (linearSection H).toRingHom =
      eval (fun i => ∑ c, y c * H (i,c)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [linearSection]
    · intro i
      simp [linearSection]
  exact DFunLike.congr_fun h f
@[simp] lemma pderiv_sectionForm (H : α × β → K) (i : α) (c : β) :
    pderiv c (sectionForm H i) = C (H (i,c)) := by
  classical
  simp [sectionForm, pderiv_X, Pi.single_apply]
@[simp] lemma linearSection_X (H : α × β → K) (i : α) :
    linearSection H (X i) = sectionForm H i := aeval_X _ _
variable [Fintype α]
lemma pderiv_linearSection (H : α × β → K) (f : MvPolynomial α K) (c : β) :
    pderiv c (linearSection H f) =
      ∑ i, C (H (i,c)) * linearSection H (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [linearSection]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, sum_add_distrib]
  | mul_X p j hp =>
    simp [map_mul, hp, pderiv_X, Pi.single_apply, apply_ite, mul_add,
      sum_add_distrib, mul_sum, mul_comm, add_comm]
    apply sum_congr rfl
    intro i _
    ring
end SliceParameters
namespace SliceParameters
open MvPolynomial
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
def singularSystem {R β : Type*} [CommRing R] (f : MvPolynomial β R) :
    Option β → MvPolynomial β R := fun j => match j with
    | none => f
    | some i => pderiv i f
def singularDegrees {β : Type*} (r : ℕ) : Option β → ℤ :=
  fun j => match j with
    | none => r
    | some _ => (r-1 : ℕ)
lemma singularSystem_homogeneous {R β : Type*} [CommRing R] {f : MvPolynomial β R} {r : ℕ}
    (hf : f.IsHomogeneous r) (j : Option β) :
    (singularSystem f j).IsWeightedHomogeneous (fun _ : β => (1 : ℤ))
      (singularDegrees r j) := by
  cases j with
  | none => exact homogeneous_intWeight hf
  | some i => exact homogeneous_intWeight hf.pderiv
theorem generic_slice_certificate {v d n r : ℕ}
    (f : MvPolynomial (Fin (v+1)) K) (hf : f ≠ 0) (hhom : f.IsHomogeneous r)
    (hdim : ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      span (range (fun i => pderiv i f))) ≤ n)
    (hn : n+d < v+1) [IsAlgClosed L]
    (H : Fin (v+1) × Fin (d+1) → L) (hH : AlgebraicIndependent K H) :
    ∃ D : ℕ, Surjective
      (macaulayMatrix (singularDegrees r)
        (singularSystem (linearSection H (map (algebraMap K L) f))) D).mulVec := by
  classical
  let g := linearSection H (map (algebraMap K L) f)
  have hg : g.IsHomogeneous r := linearSection_homogeneous H (hhom.map _)
  have hz : ∀ y ∈ zeroLocus L (span (range (singularSystem g))), y = 0 := by
    intro y hy
    have hh (j : Option (Fin (d+1))) : eval y (singularSystem g j) = 0 := by
      exact hy _ Ideal.mem_span_range_self
    apply generic_homogeneous_slice f hf hhom hdim hn H hH y
    · have h := hh none
      simpa only [singularSystem, g, eval_linearSection, eval_map, aeval_def] using h
    · intro c
      have h := hh (some c)
      simp only [singularSystem, g, pderiv_linearSection, map_sum, map_mul, eval_C,
        eval_linearSection, pderiv_map, eval_map] at h
      simpa only [mul_comm, aeval_def] using h
  obtain ⟨D,hD⟩ := homogeneous_piece_certificate
    (span (range (singularSystem g))) hz
  refine ⟨D, (macaulay_surjective_iff _ _ (singularSystem_homogeneous hg) D).mpr ?_⟩
  intro p hp
  exact hD p (intWeight_homogeneous hp)
end SliceParameters
namespace SliceParameters
open MvPolynomial
lemma linearSection_map {K L α β : Type*} [CommRing K] [CommRing L] [Fintype β]
    (φ : K →+* L) (H : α × β → K) (f : MvPolynomial α K) :
    map φ (linearSection H f) = linearSection (fun i => φ (H i)) (map φ f) := by
  apply MvPolynomial.induction_on f
  · intro a
    simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro p i hp
    simp only [map_mul, linearSection_X, hp, map_X,
      sectionForm, map_sum, map_C]
end SliceParameters
end

section
namespace SliceParameters
open MvPolynomial
lemma singularSystem_map {K L β : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (f : MvPolynomial β K) (j : Option β) :
    map φ (singularSystem f j) = singularSystem (map φ f) j := by
  cases j with
  | none => rfl
  | some i => exact pderiv_map.symm
def universalSection {σ α β : Type*} [Fintype β]
    (F : MvPolynomial α (MvPolynomial σ ℤ)) :
    MvPolynomial β (MvPolynomial (σ ⊕ (α × β)) ℤ) :=
  linearSection (fun i => X (Sum.inr i)) (map (rename (R := ℤ) (fun i : σ => (Sum.inl i : σ ⊕ (α × β)))).toRingHom F)
lemma universalSection_specialize {K σ α β : Type*} [CommRing K] [Fintype β]
    (F : MvPolynomial α (MvPolynomial σ ℤ)) (θ : σ → K) (H : α × β → K) :
    map (eval₂Hom (Int.castRingHom K) (Sum.elim θ H)) (universalSection F) =
      linearSection H (map (eval₂Hom (Int.castRingHom K) θ) F) := by
  rw [universalSection, linearSection_map, map_map]
  have he : (eval₂Hom (Int.castRingHom K) (Sum.elim θ H)).comp (rename (R := ℤ) (fun i : σ => (Sum.inl i : σ ⊕ (α × β)))).toRingHom =
      eval₂Hom (Int.castRingHom K) θ := by
    ext i <;> simp
  rw [he]
  have hH : (fun i : α × β =>
      eval₂Hom (Int.castRingHom K) (Sum.elim θ H) (X (Sum.inr i))) = H := by
    funext i
    exact eval₂_X _ _ _
  rw [hH]
lemma universalSection_macaulay_map {M σ α β : Type*} [Field M] [Fintype β]
    (F : MvPolynomial α (MvPolynomial σ ℤ)) (r D : ℕ)
    (t : σ → M) (A : α × β → M) :
    (macaulayMatrix (singularDegrees r)
      (singularSystem (universalSection (β := β) F)) D).map
        (eval₂Hom (Int.castRingHom M) (Sum.elim t A)) =
      macaulayMatrix (singularDegrees r)
        (singularSystem (linearSection A (map (eval₂Hom (Int.castRingHom M) t) F))) D := by
  rw [← macaulayMatrix_map]
  apply congrArg (fun Q => macaulayMatrix (singularDegrees r) Q D)
  funext j
  rw [singularSystem_map, universalSection_specialize]
theorem transfer_section_certificate {K L σ α β : Type*}
    [Field K] [Field L] [CharZero L] [Infinite L] [Fintype β]
    (F : MvPolynomial α (MvPolynomial σ ℤ)) (r D : ℕ)
    (θ : σ → K) (H : α × β → K)
    (h : Surjective
      (macaulayMatrix (singularDegrees r)
        (singularSystem (linearSection H
          (map (eval₂Hom (Int.castRingHom K) θ) F))) D).mulVec) :
    ∃ θ' : σ → L, ∃ H' : α × β → L,
      Surjective
        (macaulayMatrix (singularDegrees r)
          (singularSystem (linearSection H'
            (map (eval₂Hom (Int.castRingHom L) θ') F))) D).mulVec := by
  classical
  let P := macaulayMatrix (singularDegrees r) (singularSystem (universalSection (β := β) F)) D
  have hp : Surjective
      (P.map (eval₂Hom (Int.castRingHom K) (Sum.elim θ H))).mulVec := by
    dsimp only [P]
    rwa [universalSection_macaulay_map]
  obtain ⟨w,hw⟩ := integer_polynomial_rank_transfer (L := L) P (Sum.elim θ H) hp
  refine ⟨fun i => w (Sum.inl i), fun i => w (Sum.inr i), ?_⟩
  have hw' : Sum.elim (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) = w := by
    funext i
    cases i <;> rfl
  dsimp only [P] at hw
  rw [← universalSection_macaulay_map, hw']
  exact hw
end SliceParameters
namespace SliceParameters
open MvPolynomial
lemma macaulay_no_nonzero_zero {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]
    (e : ι → ℤ) (F : ι → MvPolynomial σ K)
    (hF : ∀ i, (F i).IsWeightedHomogeneous (fun _ : σ => (1 : ℤ)) (e i)) (D : ℕ)
    (h : Surjective (macaulayMatrix e F D).mulVec)
    (y : σ → K) (hy : ∀ i, eval y (F i) = 0) : y = 0 := by
  classical
  have hz : y ∈ zeroLocus K (span (range F)) := by
    rw [zeroLocus_span]
    rintro _ ⟨i,rfl⟩
    exact hy i
  have hD := (macaulay_surjective_iff e F hF D).mp h
  ext j
  have hx : (X j : MvPolynomial σ K)^D ∈ span (range F) :=
    hD _ (homogeneous_intWeight (by simpa only [one_mul] using (isHomogeneous_X K j).pow D))
  have hv : y j ^ D = 0 := by simpa using hz _ hx
  by_contra hj
  exact pow_ne_zero D hj hv
theorem certificate_smooth_equations {K β : Type*} [Field K] [Fintype β]
    (g : MvPolynomial β K) (r D : ℕ) (hg : g.IsHomogeneous r)
    (h : Surjective
      (macaulayMatrix (singularDegrees r) (singularSystem g) D).mulVec) :
    ∀ y : β → K, eval y g = 0 → (∀ j, eval y (pderiv j g) = 0) → y = 0 := by
  intro y hy hd
  apply macaulay_no_nonzero_zero _ _ (singularSystem_homogeneous hg) D h y
  intro j
  cases j with
  | none => exact hy
  | some j => exact hd j
end SliceParameters
namespace SliceParameters
open MvPolynomial
universe u v
variable (K : Type u) [Field K] (ι : Type v)
abbrev GenericClosed := AlgebraicClosure (FractionRing (MvPolynomial ι K))
def independentParameters : ι → GenericClosed K ι := fun i =>
  algebraMap (FractionRing (MvPolynomial ι K)) (GenericClosed K ι)
    (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X i))
lemma independentParameters_independent : AlgebraicIndependent K (independentParameters K ι) := by
  let R := MvPolynomial ι K
  let Q := FractionRing R
  have hQ : AlgebraicIndependent K (fun i : ι => algebraMap R Q (X i)) :=
    (MvPolynomial.algebraicIndependent_X ι K).map'
      (f := toAlgHom K R Q) (IsFractionRing.injective R Q)
  exact hQ.map' (f := toAlgHom K Q (GenericClosed K ι))
    (RingHom.injective (algebraMap Q (GenericClosed K ι)))
end SliceParameters
namespace SliceParameters
open MvPolynomial
universe u v
lemma specialize_tower {K L σ α : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (F : MvPolynomial α (MvPolynomial σ ℤ)) (θ : σ → K) :
    map φ (map (eval₂Hom (Int.castRingHom K) θ) F) =
      map (eval₂Hom (Int.castRingHom L) (fun i => φ (θ i))) F := by
  rw [map_map]
  apply congrArg (fun ψ : MvPolynomial σ ℤ →+* L => map ψ F)
  ext i <;> simp
theorem exists_complex_smooth_section {K : Type u} [Field K] {σ : Type v}
    {v d n r : ℕ} (F : MvPolynomial (Fin (v+1)) (MvPolynomial σ ℤ))
    (hF : F.IsHomogeneous r) (θ : σ → K)
    (hf : map (eval₂Hom (Int.castRingHom K) θ) F ≠ 0)
    (hdim : ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      span (range (fun i => pderiv i
        (map (eval₂Hom (Int.castRingHom K) θ) F)))) ≤ n)
    (hn : n+d < v+1) :
    ∃ θ' : σ → ℂ, ∃ H' : Fin (v+1) × Fin (d+1) → ℂ,
      let g := linearSection H' (map (eval₂Hom (Int.castRingHom ℂ) θ') F)
      g ≠ 0 ∧ g.IsHomogeneous r ∧
      (∀ y : Fin (d+1) → ℂ, eval y g = 0 →
        (∀ j, eval y (pderiv j g) = 0) → y = 0) := by
  classical
  let M := GenericClosed K (Fin (v+1) × Fin (d+1))
  let H := independentParameters K (Fin (v+1) × Fin (d+1))
  obtain ⟨D,hD⟩ := generic_slice_certificate
    (L := M) _ hf (hF.map _) hdim hn H (independentParameters_independent K _)
  rw [specialize_tower] at hD
  obtain ⟨t,A,hA⟩ := transfer_section_certificate (L := ℂ) F r D
    (fun i => algebraMap K M (θ i)) H hD
  refine ⟨t,A, ?_⟩
  let g := linearSection A (map (eval₂Hom (Int.castRingHom ℂ) t) F)
  have hg : g.IsHomogeneous r := linearSection_homogeneous A (hF.map _)
  have hs := certificate_smooth_equations g r D hg hA
  refine ⟨?_,hg,hs⟩
  intro h
  change g = 0 at h
  have hzero := hs (fun _ => 1) (by rw [h, map_zero]) (by
    intro j
    rw [h, map_zero, map_zero])
  exact one_ne_zero (congrFun hzero (0 : Fin (d+1)))
end SliceParameters
namespace SliceParameters
open MvPolynomial
lemma gradientIdeal_rename {K α β : Type*} [CommRing K]
    (e : α ≃ β) (f : MvPolynomial α K) :
    span (range (fun j => pderiv j (rename e f))) =
      (span (range (fun i => pderiv i f))).map
        (renameEquiv K e).toRingEquiv.toRingHom := by
  rw [map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨pderiv (e.symm j) f,⟨e.symm j,rfl⟩,?_⟩
    change rename e (pderiv (e.symm j) f) = pderiv j (rename e f)
    rw [← pderiv_rename e.injective,e.apply_symm_apply]
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨e i,pderiv_rename e.injective i f⟩
lemma gradientDimension_rename {K α β : Type*} [CommRing K]
    (e : α ≃ β) (f : MvPolynomial α K) :
    ringKrullDim (MvPolynomial β K ⧸ span (range (fun j => pderiv j (rename e f)))) =
      ringKrullDim (MvPolynomial α K ⧸ span (range (fun i => pderiv i f))) := by
  exact ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv _ _ (renameEquiv K e).toRingEquiv (gradientIdeal_rename e f)).symm
lemma nonzero_of_gradientDimension {K α : Type*} [Field K] [Fintype α]
    (f : MvPolynomial α K) (n : ℕ)
    (hdim : ringKrullDim (MvPolynomial α K ⧸
      span (range (fun i => pderiv i f))) ≤ n)
    (hn : n < card α) : f ≠ 0 := by
  intro h
  rw [h] at hdim
  have hz : span (range (fun i : α => pderiv i (0 : MvPolynomial α K))) = ⊥ := by
    apply le_antisymm _ bot_le
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp
  rw [hz,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing] at hdim
  have hdim' : ((card α : ℕ) : WithBot ℕ∞) ≤ n := by simpa using hdim
  have hi : card α ≤ n := by exact_mod_cast hdim'
  omega
theorem exists_complex_smooth_section_finite {K α σ : Type} [Field K] [Fintype α]
    {v d n r : ℕ} (hv : card α = v+1)
    (F : MvPolynomial α (MvPolynomial σ ℤ)) (hF : F.IsHomogeneous r) (θ : σ → K)
    (hf : map (eval₂Hom (Int.castRingHom K) θ) F ≠ 0)
    (hdim : ringKrullDim (MvPolynomial α K ⧸
      span (range (fun i => pderiv i
        (map (eval₂Hom (Int.castRingHom K) θ) F)))) ≤ n)
    (hn : n+d < v+1) :
    ∃ θ' : σ → ℂ, ∃ H' : α × Fin (d+1) → ℂ,
      let g := linearSection H' (map (eval₂Hom (Int.castRingHom ℂ) θ') F)
      g ≠ 0 ∧ g.IsHomogeneous r ∧
      (∀ y : Fin (d+1) → ℂ, eval y g = 0 →
        (∀ j, eval y (pderiv j g) = 0) → y = 0) := by
  classical
  let e : α ≃ Fin (v+1) := equivFinOfCardEq hv
  let F' := rename e F
  have he (L : Type) [CommRing L] (t : σ → L) :
      map (eval₂Hom (Int.castRingHom L) t) F' =
        rename e (map (eval₂Hom (Int.castRingHom L) t) F) := by
    exact map_rename _ _ _
  have hf' : map (eval₂Hom (Int.castRingHom K) θ) F' ≠ 0 := by
    rw [he]
    exact fun h => hf ((rename_injective _ e.injective).eq_iff.mp (h.trans (map_zero _).symm))
  have hd' : ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      span (range (fun i => pderiv i
        (map (eval₂Hom (Int.castRingHom K) θ) F')))) ≤ n := by
    rw [he,gradientDimension_rename]
    exact hdim
  obtain ⟨t,H,hh⟩ := exists_complex_smooth_section F' hF.rename_isHomogeneous θ hf' hd' hn
  refine ⟨t,(fun ij => H (e ij.1,ij.2)),?_⟩
  have hl (f : MvPolynomial α ℂ) :
      linearSection H (rename e f) = linearSection (fun ij => H (e ij.1,ij.2)) f := by
    have hhom : (linearSection H).comp (rename e) =
        linearSection (fun ij => H (e ij.1,ij.2)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply,rename_X,linearSection_X]
      rfl
    exact DFunLike.congr_fun hhom f
  rw [he,hl] at hh
  exact hh
end SliceParameters
namespace Parameters
abbrev selectorIndex (k : ℕ) := (k-1) / 3
end Parameters
end

section
namespace Conductor
open Module
section Conductor
variable (B A : Type*) [CommRing B] [CommRing A] [Algebra B A]
def algebraConductor : Ideal B :=
  { carrier := {a | ∀ x : A, ∃ b : B, algebraMap B A b = algebraMap B A a * x}
    zero_mem' := by intro x; exact ⟨0, by simp⟩, add_mem' := by
      intro a b ha hb x
      obtain ⟨c, hc⟩ := ha x
      obtain ⟨d, hd⟩ := hb x
      exact ⟨c+d, by simp only [map_add, hc, hd, add_mul]⟩
    smul_mem' := by
      intro a b hb x
      obtain ⟨c, hc⟩ := hb x
      exact ⟨a*c, by simp only [smul_eq_mul, map_mul, hc, mul_assoc]⟩ }
end Conductor
section Multiplication
variable {S B A : Type*} [CommRing S] [CommRing B] [CommRing A]
  [Algebra S B] [Algebra S A] [Algebra B A] [IsScalarTower S B A]
variable (hi : Injective (algebraMap B A))
def conductorMultiplication (a : B) (ha : a ∈ algebraConductor B A) :
    A →ₗ[S] B where
  toFun x := Classical.choose (ha x)
  map_add' x y := by
    apply hi
    rw [Classical.choose_spec (ha (x+y)), map_add,
      Classical.choose_spec (ha x), Classical.choose_spec (ha y), mul_add]
  map_smul' s x := by
    apply hi
    rw [Classical.choose_spec (ha (s • x))]
    change algebraMap B A a * (s • x) =
      (toAlgHom S B A) (s • Classical.choose (ha x))
    rw [map_smul]
    change algebraMap B A a * (s • x) = s • algebraMap B A (Classical.choose (ha x))
    rw [Classical.choose_spec (ha x), mul_smul_comm]
@[simp] theorem conductorMultiplication_spec (a : B) (ha : a ∈ algebraConductor B A) (x : A) :
    algebraMap B A (conductorMultiplication (S := S) hi a ha x) = algebraMap B A a * x :=
  Classical.choose_spec (ha x)
@[simp] theorem conductorMultiplication_algebraMap (a : B)
    (ha : a ∈ algebraConductor B A) (b : B) :
    conductorMultiplication (S := S) hi a ha (algebraMap B A b) = a*b := by
  apply hi
  simp
end Multiplication
section DualImage
variable {S B A : Type*} [CommRing S] [IsDomain S] [CommRing B] [CommRing A]
  [Algebra S B] [Algebra S A] [Algebra B A] [IsScalarTower S B A]
  [NoZeroSMulDivisors S A]
variable (hi : Injective (algebraMap B A))
  (hden : ∀ x : A, ∃ s : S, s ≠ 0 ∧ ∃ b : B, s • x = algebraMap B A b)
  (lam : B →ₗ[S] S) (e : B ≃ₗ[S] Dual S B)
  (he : ∀ a b : B, e a b = lam (a*b))
include hi hden e he
theorem in_dual_restriction_image_iff (a : B) :
    (∃ ℓ : A →ₗ[S] S, ∀ b : B, ℓ (algebraMap B A b) = lam (a*b)) ↔
      a ∈ algebraConductor B A := by
  constructor
  · rintro ⟨ℓ, hℓ⟩ x
    let ψ : B →ₗ[S] S :=
      { toFun := fun b => ℓ (algebraMap B A b * x)
        map_add' := by intro b c; simp [add_mul]
        map_smul' := by
          intro s b
          change ℓ ((toAlgHom S B A) (s • b) * x) = _
          rw [map_smul, smul_mul_assoc, map_smul]
          rfl }
    let c : B := e.symm ψ
    have hc (b : B) : e c b = ℓ (algebraMap B A b*x) := by
      change e (e.symm ψ) b = ψ b
      rw [e.apply_symm_apply]
    obtain ⟨s, hs, z, hz⟩ := hden x
    have hsc : s • c = a*z := by
      apply e.injective
      ext b
      calc
        e (s • c) b = s • (e c b) := by simp
        _ = s • ℓ (algebraMap B A b*x) := by rw [hc]
        _ = ℓ (algebraMap B A b * (s • x)) := by
          rw [mul_smul_comm, map_smul]
        _ = lam (a*(b*z)) := by rw [hz, ← map_mul, hℓ]
        _ = e (a*z) b := by rw [he]; congr 1; ring
    refine ⟨c, ?_⟩
    apply smul_right_injective A hs
    calc
      s • algebraMap B A c = (toAlgHom S B A) (s • c) := by rw [map_smul]; rfl
      _ = algebraMap B A (a*z) := by rw [hsc]; rfl
      _ = algebraMap B A a * (s • x) := by rw [map_mul, hz]
      _ = s • (algebraMap B A a * x) := mul_smul_comm _ _ _
  · intro ha
    refine ⟨lam.comp (conductorMultiplication hi a ha), ?_⟩
    intro b
    simp
end DualImage
end Conductor
namespace Conductor
open Module
section SmithDual
variable {S V W ι : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W]
  [Fintype ι]
theorem exists_dual_cokernel_equiv (b : Basis ι S W) (i : V →ₗ[S] W)
    (hi : Injective i) (hrank : finrank S V = finrank S W) :
    Nonempty ((W ⧸ LinearMap.range i) ≃ₗ[S]
      ((Dual S V) ⧸ LinearMap.range i.dualMap)) := by
  classical
  let j := LinearEquiv.ofInjective i hi
  have hrank' : finrank S (LinearMap.range i) = finrank S W := by
    rw [← j.finrank_eq, hrank]
  obtain ⟨bw, a, bn, hh⟩ := (LinearMap.range i).exists_smith_normal_form_of_rank_eq b hrank'
  let bv : Basis ι S V := bn.map j.symm
  have hib (k : ι) : i (bv k) = a k • bw k := by
    change i (j.symm (bn k)) = a k • bw k
    rw [← hh]
    exact congrArg Subtype.val (j.apply_symm_apply (bn k))
  let α : W ≃ₗ[S] Dual S V := bw.equiv bv.dualBasis (Equiv.refl ι)
  let β : V ≃ₗ[S] Dual S W := bv.equiv bw.dualBasis (Equiv.refl ι)
  have hid : α.toLinearMap.comp i = i.dualMap.comp β.toLinearMap := by
    apply bv.ext
    intro k
    apply bv.ext
    intro l
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.dualMap_apply]
    rw [hib, map_smul, show α (bw k) = bv.dualBasis k by simp [α],
      show β (bv k) = bw.dualBasis k by simp [β], hib]
    simp only [LinearMap.smul_apply, LinearMap.map_smul, Basis.dualBasis_apply]
    by_cases h : k = l
    · simp [h]
    · simp [h]
  have hr : Submodule.map α.toLinearMap (LinearMap.range i) = LinearMap.range i.dualMap := by
    rw [← LinearMap.range_comp, hid, LinearMap.range_comp]
    rw [β.range, Submodule.map_top]
  exact ⟨Submodule.Quotient.equiv _ _ α hr⟩
end SmithDual
end Conductor
namespace Conductor
open Polynomial Module Matrix
section MonicPairing
variable {R : Type*} [CommRing R] [Nontrivial R]
variable {f : R[X]} (hf : f.Monic)
def topRemainderCoefficient : AdjoinRoot f →ₗ[R] R :=
  (Polynomial.lcoeff R (f.natDegree-1)).comp (modByMonicHom hf)
def coefficientPairing : AdjoinRoot f →ₗ[R] Dual R (AdjoinRoot f) :=
  (lmul R (AdjoinRoot f)).toLinearMap.compr₂ (topRemainderCoefficient hf)
omit [Nontrivial R] in
@[simp] theorem coefficientPairing_apply (a b : AdjoinRoot f) :
    coefficientPairing hf a b = topRemainderCoefficient hf (a*b) := rfl
theorem topRemainderCoefficient_pow {l : ℕ} (hl : l < f.natDegree) :
    topRemainderCoefficient hf (root f ^ l) =
      if f.natDegree-1 = l then 1 else 0 := by
  change (modByMonicHom hf (root f ^ l)).coeff _ = _
  rw [show root f ^ l = AdjoinRoot.mk f (X ^ l) by simp]
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr]
  · simp [coeff_X_pow]
  · simpa only [degree_X_pow, degree_eq_natDegree hf.ne_zero, Nat.cast_lt] using hl
def pairingMatrix : Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  toMatrix (powerBasisAux' hf)
    (powerBasisAux' hf).dualBasis (coefficientPairing hf)
omit [Nontrivial R] in
theorem pairingMatrix_apply (i j : Fin f.natDegree) :
    pairingMatrix hf i j =
      topRemainderCoefficient hf (root f ^ ((i : ℕ) + j)) := by
  rw [pairingMatrix, toMatrix_apply, Basis.dualBasis_repr,
    coefficientPairing_apply]
  have hb (l : Fin f.natDegree) :
      powerBasisAux' hf l = root f ^ (l : ℕ) :=
    (powerBasis' hf).basis_eq_pow l
  rw [hb, hb, ← pow_add, add_comm]
theorem pairingMatrix_reverse_det :
    ((pairingMatrix hf).submatrix id Fin.revPerm).det = 1 := by
  let A := (pairingMatrix hf).submatrix id Fin.revPerm
  have ha (i j : Fin f.natDegree) :
      A i j = topRemainderCoefficient hf
        (root f ^ ((i : ℕ) + (f.natDegree-1-j))) := by
    simp only [A, submatrix_apply, id_eq, pairingMatrix_apply, Fin.revPerm_apply, Fin.val_rev]
    congr 2; omega
  have htri : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    rw [ha, topRemainderCoefficient_pow hf (by omega)]
    rw [ite_eq_right (by omega)]
  rw [Matrix.det_of_isLowerTriangular A htri]
  have hdiag (i : Fin f.natDegree) : A i i = 1 := by
    rw [ha, topRemainderCoefficient_pow hf (by omega)]
    rw [ite_eq_left (by omega)]
  simp only [hdiag, Finset.prod_const_one]
theorem pairingMatrix_det_isUnit : IsUnit (pairingMatrix hf).det := by
  have h : IsUnit (((pairingMatrix hf).submatrix id Fin.revPerm).det) := by
    rw [pairingMatrix_reverse_det hf]
    exact isUnit_one
  rw [Matrix.det_permute'] at h
  exact isUnit_of_mul_isUnit_right h
def coefficientPairingEquiv :
    AdjoinRoot f ≃ₗ[R] Dual R (AdjoinRoot f) :=
  Matrix.toLinOfInv (powerBasisAux' hf)
    (powerBasisAux' hf).dualBasis
    (Matrix.mul_nonsing_inv _ (pairingMatrix_det_isUnit hf))
    (Matrix.nonsing_inv_mul _ (pairingMatrix_det_isUnit hf))
@[simp] theorem coefficientPairingEquiv_apply (a b : AdjoinRoot f) :
    coefficientPairingEquiv hf a b = topRemainderCoefficient hf (a*b) := by
  change (Matrix.toLin (powerBasisAux' hf)
    (powerBasisAux' hf).dualBasis (pairingMatrix hf)) a b = _
  rw [pairingMatrix, Matrix.toLin_toMatrix]
  rfl
end MonicPairing
end Conductor
namespace Conductor
open Module
section Colength
variable {S B A : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [CommRing B] [CommRing A] [Algebra S B] [Algebra S A] [Algebra B A]
  [IsScalarTower S B A] [NoZeroSMulDivisors S A] [Module.Finite S A]
omit [IsPrincipalIdealRing S] [NoZeroSMulDivisors S A] in
theorem finrank_eq_of_denominators
    (hi : Injective (algebraMap B A))
    (hden : ∀ x : A, ∃ s : S, s ≠ 0 ∧ ∃ b : B, s • x = algebraMap B A b) :
    finrank S B = finrank S A := by
  let i : B →ₗ[S] A := (toAlgHom S B A).toLinearMap
  have ht : Module.IsTorsion S (A ⧸ LinearMap.range i) := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨s, hs, b, hb⟩ := hden x
      refine ⟨⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hs⟩, ?_⟩
      change s • (Submodule.Quotient.mk x : A ⧸ LinearMap.range i) = 0
      rw [← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, hb.symm⟩
  have hr := (LinearMap.range i).finrank_quotient_add_finrank
  rw [ht.finrank_eq_zero, zero_add] at hr
  exact (LinearEquiv.ofInjective i hi).finrank_eq.trans hr
end Colength
end Conductor
namespace Conductor
open Polynomial Module
section RootEmbedding
variable {Q L : Type*} [Field Q] [Field L] [Algebra Q L]
variable {f : Q[X]} (hf : f.Monic)
def rootEvaluation : AdjoinRoot f →ₐ[Q] ((f.rootSet L) → L) :=
  AlgHom.pi fun x => AdjoinRoot.liftAlgHom f (ofId Q L) x.val (aeval_eq_zero_of_mem_rootSet x.property)
@[simp] theorem rootEvaluation_mk (p : Q[X]) (x : f.rootSet L) :
    rootEvaluation (f := f) (AdjoinRoot.mk f p) x = aeval x.val p := by
  rfl
include hf in
theorem rootEvaluation_injective (hsep : f.Separable)
    (hsplit : (f.map (algebraMap Q L)).Splits) :
    Injective (rootEvaluation (f := f) (L := L)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  let p := modByMonicHom hf z
  have hpz : AdjoinRoot.mk f p = z := AdjoinRoot.mk_leftInverse hf z
  have hpd : p.degree < f.degree := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    exact degree_modByMonic_lt g hf
  have hp : p = 0 := by
    by_contra hp
    have hpmap : p.map (algebraMap Q L) ≠ 0 := mt
      (fun h => Polynomial.map_injective _ (algebraMap Q L).injective (h.trans (Polynomial.map_zero _).symm)) hp
    have hc : card (f.rootSet L) = f.natDegree := by
      exact card_rootSet_eq_natDegree hsep hsplit
    have hd : (p.map (algebraMap Q L)).natDegree < card (f.rootSet L) := by
      rw [natDegree_map, hc]
      exact natDegree_lt_natDegree hp hpd
    apply hpmap
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (p.map (algebraMap Q L)) (f := fun x : f.rootSet L => x.val) Subtype.val_injective ?_ hd
    intro x
    have := congrFun hz x
    rw [← hpz, rootEvaluation_mk] at this
    simpa only [eval_map, aeval_def, Pi.zero_apply] using this
  rw [← hpz, hp, map_zero]
end RootEmbedding
section Normalization
variable {S Q : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
variable {f : Q[X]} (hf : f.Monic) (hsep : f.Separable)
include hf hsep in
theorem finite_integralClosure_adjoinRoot :
    Module.Finite S (integralClosure S (AdjoinRoot f)) := by
  let L := f.SplittingField
  let : IsSeparable Q L :=
    Algebra.isSeparable_of_separable_splitting_field Q L hsep
  let : Module.Finite S (integralClosure S L) :=
    IsIntegralClosure.finite S Q L (integralClosure S L)
  let ev (x : f.rootSet L) : AdjoinRoot f →ₐ[S] L :=
    (AdjoinRoot.liftAlgHom f (ofId Q L) x.val
      (aeval_eq_zero_of_mem_rootSet x.property)).restrictScalars S
  let ι : integralClosure S (AdjoinRoot f) →ₗ[S] (f.rootSet L → integralClosure S L) :=
    { toFun := fun z x => ⟨ev x z.val, IsIntegral.map (ev x) z.property⟩
      map_add' := by intro z w; ext x; simp
      map_smul' := by intro s z; ext x; simp }
  apply Module.Finite.of_injective ι
  intro z w h
  apply Subtype.ext
  apply rootEvaluation_injective hf hsep (SplittingField.splits f)
  funext x
  exact congrArg Subtype.val (congrFun h x)
end Normalization
end Conductor
end

section
namespace Conductor
open Polynomial Module
section GenericLattice
variable {S Q : Type*} [CommRing S] [IsDomain S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
variable (f : S[X])
def genericBaseChange :
    AdjoinRoot f →ₐ[S] AdjoinRoot (f.map (algebraMap S Q)) :=
  AdjoinRoot.mapAlgHom (ofId S Q) f (f.map (algebraMap S Q)) (dvd_refl _)
omit [IsDomain S] [IsFractionRing S Q] in
@[simp] theorem genericBaseChange_mk (g : S[X]) :
    genericBaseChange (Q := Q) f (AdjoinRoot.mk f g) =
      AdjoinRoot.mk (f.map (algebraMap S Q)) (g.map (algebraMap S Q)) := by
  change aeval (root (f.map (algebraMap S Q))) g = _
  exact aeval_eq_of_algebra (R := S) (S := Q) _ g
omit [IsDomain S] in
theorem genericBaseChange_injective (hf : f.Monic) :
    Injective (genericBaseChange (Q := Q) f) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [genericBaseChange_mk, mk_eq_zero] at hz
  rw [mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hf]
  apply Polynomial.map_injective (algebraMap S Q) (IsFractionRing.injective S Q)
  rw [Polynomial.map_zero, map_modByMonic _ hf,
    (modByMonic_eq_zero_iff_dvd (hf.map _)).mpr hz]
theorem genericBaseChange_denominators
    (x : AdjoinRoot (f.map (algebraMap S Q))) :
    ∃ s : S, s ≠ 0 ∧ ∃ b : AdjoinRoot f,
      s • x = genericBaseChange (Q := Q) f b := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨s, hs, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors S) p
  refine ⟨s, mem_nonZeroDivisors_iff_ne_zero.mp hs,
    AdjoinRoot.mk f (IsLocalization.integerNormalization (nonZeroDivisors S) p), ?_⟩
  rw [genericBaseChange_mk, hp]
  exact (map_smul (((mkₐ (f.map (algebraMap S Q))).restrictScalars S).toLinearMap) s p).symm
variable (hf : f.Monic)
def normalizationInclusion :
    AdjoinRoot f →ₐ[S] integralClosure S (AdjoinRoot (f.map (algebraMap S Q))) := by
  haveI : Module.Finite S (AdjoinRoot f) := hf.finite_adjoinRoot
  exact (genericBaseChange (Q := Q) f).codRestrict _
    (fun z => IsIntegral.map (genericBaseChange (Q := Q) f) (Algebra.IsIntegral.isIntegral z))
omit [IsDomain S] in
theorem normalizationInclusion_injective :
    Injective (normalizationInclusion (Q := Q) f hf) := by
  intro z w h
  apply genericBaseChange_injective (Q := Q) f hf
  exact congrArg Subtype.val h
theorem normalizationInclusion_denominators
    (x : integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))) :
    ∃ s : S, s ≠ 0 ∧ ∃ b : AdjoinRoot f,
      s • x = normalizationInclusion (Q := Q) f hf b := by
  obtain ⟨s, hs, b, hb⟩ := genericBaseChange_denominators f x.val
  exact ⟨s, hs, b, Subtype.ext hb⟩
end GenericLattice
end Conductor
namespace Conductor
open Polynomial Module
section ActualNormalization
variable {S Q : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
variable {f : S[X]} (hf : f.Monic)
omit [IsDomain S] [IsPrincipalIdealRing S] in
theorem normalization_torsionFree : NoZeroSMulDivisors S (integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))) := by
  let ι : (integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))) →ₗ[S] AdjoinRoot (f.map (algebraMap S Q)) :=
    (integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))).val.toLinearMap
  have : NoZeroSMulDivisors S (AdjoinRoot (f.map (algebraMap S Q))) := by
    constructor
    intro s x h
    rw [← IsScalarTower.algebraMap_smul Q s x] at h
    rcases eq_zero_or_eq_zero_of_smul_eq_zero h with hs | hx
    · exact Or.inl ((IsFractionRing.injective S Q) (hs.trans (map_zero _).symm))
    · exact Or.inr hx
  exact Injective.noZeroSMulDivisors ι Subtype.val_injective
    (map_zero ι) (map_smul ι)
end ActualNormalization
end Conductor
namespace Conductor
open Polynomial Matrix Module
section Eigenbasis
variable {Q L ι : Type*} [Field Q] [Field L] [Algebra Q L]
  [Fintype ι] [DecidableEq ι]
theorem exists_splitting_eigenbasis (T : SquareMatrix ι Q)
    (hsep : T.charpoly.Separable)
    (hsplit : (T.charpoly.map (algebraMap Q L)).Splits) :
    ∃ b : Basis (T.charpoly.rootSet L) L (ι → L),
      ∀ μ, (T.map (algebraMap Q L)) *ᵥ b μ = μ.val • b μ := by
  classical
  let U := T.map (algebraMap Q L)
  have he (μ : T.charpoly.rootSet L) : Module.End.HasEigenvalue U.mulVecLin μ.val := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    change (T.map (algebraMap Q L)).charpoly.IsRoot _
    rw [charpoly_map]
    simpa only [IsRoot, eval_map, aeval_def] using (mem_rootSet.mp μ.property).2
  choose v hv using fun μ => (he μ).exists_hasEigenvector
  have hvi : LinearIndependent L v :=
    Module.End.eigenvectors_linearIndependent' U.mulVecLin _ Subtype.val_injective v hv
  have hc : card (T.charpoly.rootSet L) = finrank L (ι → L) := by
    rw [card_rootSet_eq_natDegree hsep hsplit, T.charpoly_natDegree_eq_dim,
      finrank_fintype_fun_eq_card]
  let b := basisOfLinearIndependentOfCardEqFinrank' v hvi hc
  refine ⟨b, fun μ => ?_⟩
  simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank', U, Matrix.mulVecLin_apply] using (hv μ).apply_eq_smul
end Eigenbasis
section NonzeroCoordinates
variable {Q L ι γ : Type*} [Field Q] [Infinite Q] [Field L] [Algebra Q L]
  [Fintype ι] [DecidableEq ι] [Finite γ]
theorem exists_ground_vector_all_coords_ne_zero (b : Basis γ L (ι → L)) :
    ∃ v : ι → Q, ∀ j, b.repr (algebraMap Q L ∘ v) j ≠ 0 := by
  classical
  let c : (ι → Q) →ₗ[Q] (ι → L) :=
    { toFun := fun v => (algebraMap Q L) ∘ v
      map_add' := by intro x y; ext; simp
      map_smul' := by intro a x; ext; simp [Algebra.smul_def] }
  let p (j : γ) := ker ((b.coord j).restrictScalars Q |>.comp c)
  have hp (j : γ) : p j ≠ ⊤ := by
    intro h
    have hz (i : ι) : b.repr (Pi.single i 1) j = 0 := by
      have he : Pi.single i 1 ∈ p j := h ▸ Submodule.mem_top
      change b.repr (algebraMap Q L ∘ Pi.single i 1) j = 0 at he
      have hc : algebraMap Q L ∘ Pi.single i (1 : Q) = Pi.single i (1 : L) := by
        ext x; simp [Pi.single_apply, apply_ite]
      simpa only [hc] using he
    have hh : b.repr (b j) j = 0 := by
      have hb : b j = ∑ i, (b j i) • Pi.single i (1 : L) := by
        ext i; simp [Pi.single_apply]
      rw [hb, map_sum, finsetSum_apply]
      simp [hz]
    simp at hh
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨v, hv⟩
end NonzeroCoordinates
end Conductor
namespace Conductor
open Polynomial Matrix Module
section Coordinates
variable {L V γ : Type*} [Field L] [AddCommGroup V] [Module L V]
variable (b : Basis γ L V) (φ : V →ₗ[L] V) (μ : γ → L)
variable (hφ : ∀ i, φ (b i) = μ i • b i)
include hφ in
theorem eigenbasis_coord_apply (j : γ) (x : V) :
    b.coord j (φ x) = μ j * b.coord j x := by
  classical
  have he : (b.coord j).comp φ = μ j • b.coord j := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hφ, map_smul, LinearMap.smul_apply,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst i; rfl
    · simp
  exact congrArg (fun f : V →ₗ[L] L => f x) he
include hφ in
theorem eigenbasis_coord_pow (j : γ) (x : V) (n : ℕ) :
    b.coord j ((φ ^ n) x) = μ j ^ n * b.coord j x := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ', Module.End.mul_apply, eigenbasis_coord_apply b φ μ hφ,
      hn, pow_succ', mul_assoc]
include hφ in
theorem eigenbasis_coord_aeval (j : γ) (x : V) (p : L[X]) :
    b.coord j ((aeval φ p) x) = p.eval (μ j) * b.coord j x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, add_mul]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul, eigenbasis_coord_pow b φ μ hφ, eval_monomial, smul_eq_mul,
      mul_assoc]
end Coordinates
section Extension
variable {Q L ι : Type*} [Field Q] [Field L] [Algebra Q L]
  [Fintype ι] [DecidableEq ι]
theorem matrix_aeval_mulVec (T : SquareMatrix ι Q) (p : Q[X]) (v : ι → Q) :
    (aeval T.mulVecLin p) v = (aeval T p) *ᵥ v := by
  have h := Polynomial.aeval_algHom_apply
    (Matrix.toLinAlgEquiv' (R := Q) (n := ι)) T p
  exact congrArg (fun f : (ι → Q) →ₗ[Q] (ι → Q) => f v) h
theorem matrix_aeval_map_mulVec (T : SquareMatrix ι Q) (p : Q[X]) (v : ι → Q) :
    algebraMap Q L ∘ ((aeval T.mulVecLin p) v) =
      (aeval (T.map (algebraMap Q L)).mulVecLin (p.map (algebraMap Q L)))
        (algebraMap Q L ∘ v) := by
  rw [matrix_aeval_mulVec, matrix_aeval_mulVec]
  have hm : (aeval T p).map (algebraMap Q L) =
      aeval (T.map (algebraMap Q L)) (p.map (algebraMap Q L)) := by
    apply Polynomial.map_aeval_eq_aeval_map (R := Q) (S := SquareMatrix ι Q)
      (T := L) (U := SquareMatrix ι L) (φ := algebraMap Q L)
      (ψ := (algebraMap Q L).mapMatrix)
    ext c i j
    simp only [RingHom.comp_apply, Matrix.algebraMap_matrix_apply,
      Algebra.algebraMap_self, Matrix.map_apply, RingHom.mapMatrix_apply]
    split_ifs <;> simp_all
  rw [← hm]
  funext i
  exact (algebraMap Q L).map_mulVec (aeval T p) v i
end Extension
end Conductor
namespace Conductor
open Polynomial Matrix Module
section
variable {Q ι : Type*} [Field Q] [Fintype ι] [DecidableEq ι]
def cyclicMap (T : SquareMatrix ι Q) (v : ι → Q) :
    AdjoinRoot T.charpoly →ₗ[Q] (ι → Q) := by
  let ev : Q[X] →ₗ[Q] (ι → Q) :=
    (LinearMap.applyₗ v).comp (aeval T.mulVecLin).toLinearMap
  let I := (span ({T.charpoly} : Set Q[X])).restrictScalars Q
  exact I.liftQ ev (by
    intro p hp
    obtain ⟨g, rfl⟩ := mem_span_singleton.mp hp
    change (aeval T.mulVecLin (T.charpoly * g)) v = 0
    rw [map_mul]
    have hc : aeval T.mulVecLin T.charpoly = 0 := by
      simpa only [Matrix.charpoly_mulVecLin] using T.mulVecLin.aeval_self_charpoly
    rw [hc, zero_mul, LinearMap.zero_apply])
@[simp] theorem cyclicMap_mk (T : SquareMatrix ι Q) (v : ι → Q) (p : Q[X]) :
    cyclicMap T v (AdjoinRoot.mk T.charpoly p) = (aeval T.mulVecLin p) v := rfl
theorem cyclicMap_mul_root (T : SquareMatrix ι Q) (v : ι → Q)
    (x : AdjoinRoot T.charpoly) :
    cyclicMap T v (root T.charpoly * x) = T *ᵥ cyclicMap T v x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  change cyclicMap T v (AdjoinRoot.mk T.charpoly X * AdjoinRoot.mk T.charpoly p) = _
  rw [← map_mul, cyclicMap_mk, map_mul, aeval_X, Module.End.mul_apply, cyclicMap_mk]
  rfl
end
end Conductor
namespace Conductor
open Polynomial Matrix Module
section
variable {Q ι : Type*} [Field Q] [Infinite Q] [Fintype ι] [DecidableEq ι]
theorem exists_cyclicMap_bijective (T : SquareMatrix ι Q)
    (hsep : T.charpoly.Separable) :
    ∃ v : ι → Q, Bijective (cyclicMap T v) := by
  let L := T.charpoly.SplittingField
  obtain ⟨b, hb⟩ := exists_splitting_eigenbasis (L := L) T hsep
    (SplittingField.splits T.charpoly)
  obtain ⟨v, hv⟩ := exists_ground_vector_all_coords_ne_zero (Q := Q) b
  have hi : Injective (cyclicMap T v) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply rootEvaluation_injective T.charpoly_monic hsep (SplittingField.splits T.charpoly)
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [cyclicMap_mk] at hz
    funext μ
    rw [rootEvaluation_mk, map_zero, Pi.zero_apply]
    have hve : (aeval (T.map (algebraMap Q L)).mulVecLin (p.map (algebraMap Q L)))
        (algebraMap Q L ∘ v) = 0 := by
      rw [← matrix_aeval_map_mulVec, hz]
      ext i; simp
    have he := eigenbasis_coord_aeval b (T.map (algebraMap Q L)).mulVecLin
      (fun μ => μ.val) (fun μ => by simpa using hb μ) μ
      (algebraMap Q L ∘ v) (p.map (algebraMap Q L))
    rw [hve, map_zero] at he
    have hp : aeval μ.val p * (b.repr (algebraMap Q L ∘ v)) μ = 0 := by
      simpa only [eval_map, aeval_def, Basis.coord_apply] using he.symm
    exact (mul_eq_zero.mp hp).resolve_right (hv μ)
  let : Module.Finite Q (AdjoinRoot T.charpoly) := T.charpoly_monic.finite_adjoinRoot
  have hd : finrank Q (AdjoinRoot T.charpoly) = finrank Q (ι → Q) := by
    rw [show finrank Q (AdjoinRoot T.charpoly) = T.charpoly.natDegree from
      finrank_quotient_span_eq_natDegree, T.charpoly_natDegree_eq_dim,
      finrank_fintype_fun_eq_card]
  exact ⟨v, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
theorem exists_generic_matrix_equiv (T : SquareMatrix ι Q)
    (hsep : T.charpoly.Separable) :
    ∃ e : (ι → Q) ≃ₗ[Q] AdjoinRoot T.charpoly,
      ∀ x, e (T *ᵥ x) = root T.charpoly * e x := by
  obtain ⟨v, hv⟩ := exists_cyclicMap_bijective T hsep
  let e := LinearEquiv.ofBijective (cyclicMap T v) hv
  refine ⟨e.symm, fun x => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  change T *ᵥ x = cyclicMap T v (root T.charpoly * e.symm x)
  rw [cyclicMap_mul_root]
  exact congrArg T.mulVec (e.apply_symm_apply x).symm
end
end Conductor
namespace Conductor
section Semilocal
variable {S A : Type*} [CommRing S] [IsLocalRing S]
  [CommRing A] [Algebra S A] [Module.Finite S A]
include S in
theorem finite_maximalSpectrum_of_finite_local : Finite (MaximalSpectrum A) := by
  classical
  let m := IsLocalRing.maximalIdeal S
  let J := m.map (algebraMap S A)
  have hle (M : MaximalSpectrum A) : J ≤ M.asIdeal := by
    change m.map (algebraMap S A) ≤ M.asIdeal
    rw [Ideal.map_le_iff_le_comap]
    have hm : (M.asIdeal.comap (algebraMap S A)).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal M.asIdeal
    exact (IsLocalRing.eq_maximalIdeal hm).symm.le
  let : Algebra (S ⧸ m) (A ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
  have : IsScalarTower S (S ⧸ m) (A ⧸ J) :=
    of_algebraMap_eq fun x => rfl
  have : Module.Finite (S ⧸ m) (A ⧸ J) :=
    Module.Finite.of_restrictScalars_finite S _ _
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  have : IsArtinianRing (A ⧸ J) := IsArtinianRing.of_finite (S ⧸ m) _
  have hker : RingHom.ker (Ideal.Quotient.mk J) = J := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  let ι : MaximalSpectrum A → MaximalSpectrum (A ⧸ J) := fun M =>
    ⟨M.asIdeal.map (Ideal.Quotient.mk J),
      Ideal.IsMaximal.map_of_surjective_of_ker_le (Ideal.Quotient.mk_surjective)
        (by rw [hker]; exact hle M)⟩
  apply Finite.of_injective ι
  intro M N h
  apply MaximalSpectrum.ext
  have he := congrArg MaximalSpectrum.asIdeal h
  have hi (P : MaximalSpectrum A) :
      (P.asIdeal.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ (Ideal.Quotient.mk_surjective)]
    rw [← RingHom.ker_eq_comap_bot, hker, sup_of_le_left (hle P)]
  exact (hi M).symm.trans ((congrArg (Ideal.comap (Ideal.Quotient.mk J)) he).trans (hi N))
end Semilocal
section FieldNormalization
variable {S Q L : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Field L] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [FiniteDimensional Q L] [IsSeparable Q L]
include Q in
theorem integralClosure_isPrincipalIdealRing :
    IsPrincipalIdealRing (integralClosure S L) := by
  have : Module.Finite S (integralClosure S L) :=
    IsIntegralClosure.finite S Q L (integralClosure S L)
  have : Finite (MaximalSpectrum (integralClosure S L)) :=
    finite_maximalSpectrum_of_finite_local (S := S)
  have : IsDedekindDomain (integralClosure S L) :=
    integralClosure.isDedekindDomain S Q L
  apply IsPrincipalIdealRing.of_finite_maximals
  rw [← MaximalSpectrum.range_asIdeal]
  exact finite_range _
end FieldNormalization
end Conductor
end

section
namespace Conductor
section Coordinate
variable {O L ι : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [Field L] [Algebra O L] [IsFractionRing O L] [Finite ι]
theorem principal_coordinate (w : ι → L) (hw : ∃ i, w i ≠ 0) :
    ∃ g : L, g ≠ 0 ∧ ∃ c : ι → O,
      (∀ i, w i = algebraMap O L (c i) * g) ∧ span (range c) = ⊤ := by
  classical
  let M := Submodule.span O (range w)
  have hfg : M.FG := Submodule.fg_span (finite_range w)
  let I : FractionalIdeal (nonZeroDivisors O) L :=
    ⟨M, FractionalIdeal.isFractional_of_fg hfg⟩
  have : M.IsPrincipal := FractionalIdeal.isPrincipal I
  let g := Submodule.IsPrincipal.generator M
  have hg : g ≠ 0 := by
    intro hz
    have hm : M = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero M).mpr hz
    obtain ⟨i, hi⟩ := hw
    apply hi
    have hwi : w i ∈ M := Submodule.subset_span (mem_range_self i)
    simpa [hm] using hwi
  have hc (i : ι) : ∃ c : O, w i = c • g :=
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator M).mp
      (Submodule.subset_span (mem_range_self i))
  choose c hc using hc
  refine ⟨g, hg, c, (fun i => by simpa [Algebra.smul_def] using hc i), ?_⟩
  let J := span (range c)
  have hrep (x : L) (hx : x ∈ M) : ∃ a : O, a ∈ J ∧ x = a • g := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨c i, subset_span (mem_range_self i), hc i⟩
    | zero => exact ⟨0, J.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, J.add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨a * b, J.mul_mem_left a hb, (mul_smul _ _ _).symm⟩
  obtain ⟨a, ha, he⟩ := hrep g (Submodule.IsPrincipal.generator_mem M)
  have he' : algebraMap O L a = 1 := by
    apply (mul_right_inj' hg).mp
    simpa [Algebra.smul_def, mul_comm] using he.symm
  have ha1 : a = 1 := (IsFractionRing.injective O L) (by simpa using he')
  exact Ideal.eq_top_of_isUnit_mem J (ha1 ▸ ha) isUnit_one
end Coordinate
open scoped BigOperators
section GenericCombination
variable {K O ι γ : Type*} [Field K] [Infinite K] [CommRing O] [Algebra K O]
  [Fintype ι] [Finite γ] [Finite (MaximalSpectrum O)]
theorem simultaneous_unit_combination (v : γ → ι → O)
    (hv : ∀ j, span (range (v j)) = ⊤) :
    ∃ a : ι → K, ∀ j, IsUnit (∑ i, algebraMap K O (a i) * v j i) := by
  classical
  let ℓ (j : γ) : (ι → K) →ₗ[K] O :=
    { toFun := fun a => ∑ i, a i • v j i
      map_add' := by intro a b; simp [add_smul, sum_add_distrib]
      map_smul' := by intro c a; simp [smul_smul, Finset.smul_sum] }
  let p (j : γ × MaximalSpectrum O) : Submodule K (ι → K) :=
    (j.2.asIdeal.restrictScalars K).comap (ℓ j.1)
  have hp (j : γ × MaximalSpectrum O) : p j ≠ ⊤ := by
    intro h
    have hm : span (range (v j.1)) ≤ j.2.asIdeal := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      have ht : Pi.single i (1 : K) ∈ p j := by rw [h]; trivial
      change (∑ t, (Pi.single i (1 : K) : ι → K) t • v j.1 t) ∈ j.2.asIdeal at ht
      simpa using ht
    rw [hv] at hm
    exact j.2.isMaximal.ne_top (top_le_iff.mp hm)
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨a, fun j => ?_⟩
  by_contra hu
  obtain ⟨M, hM, hvM⟩ := exists_max_ideal_of_mem_nonunits hu
  exact ha (j, ⟨M, hM⟩) (by simpa only [p, Submodule.mem_comap,
    Submodule.restrictScalars_mem, LinearMap.coe_mk, AddHom.coe_mk, ℓ,
    Algebra.smul_def] using hvM)
end GenericCombination
section Ratios
variable {K O L ι γ : Type*} [Field K] [Infinite K]
  [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Algebra K O]
  [Field L] [Algebra O L] [IsFractionRing O L] [Algebra K L] [IsScalarTower K O L]
  [Fintype ι] [Finite γ] [Finite (MaximalSpectrum O)]
theorem simultaneous_coordinate_generator (w : ι → γ → L)
    (hw : ∀ j, ∃ i, w i j ≠ 0) :
    ∃ a : ι → K,
      (∀ j, (∑ i, algebraMap K L (a i) * w i j) ≠ 0) ∧
      ∀ i j, ∃ c : O, w i j = algebraMap O L c *
        (∑ t, algebraMap K L (a t) * w t j) := by
  classical
  choose g hg c hc hspan using fun j => principal_coordinate (O := O) (fun i => w i j) (hw j)
  obtain ⟨a, ha⟩ := simultaneous_unit_combination (K := K) c hspan
  let u (j : γ) : Oˣ := (ha j).unit
  have hu (j : γ) : (u j : O) = ∑ i, algebraMap K O (a i) * c j i := (ha j).unit_spec
  have hh (j : γ) : (∑ i, algebraMap K L (a i) * w i j) =
      algebraMap O L (u j) * g j := by
    rw [hu, map_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [map_mul, ← algebraMap_apply K O L, hc]
    ring
  refine ⟨a, fun j => ?_, fun i j => ?_⟩
  · rw [hh]
    exact mul_ne_zero ((u j).isUnit.map (algebraMap O L)).ne_zero (hg j)
  · refine ⟨c j i * ↑(u j)⁻¹, ?_⟩
    rw [hh, hc, map_mul]
    have hi : algebraMap O L (↑(u j)⁻¹ : O) * algebraMap O L (u j) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc
      algebraMap O L (c j i) * g j =
          algebraMap O L (c j i) * (1 * g j) := by rw [one_mul]
      _ = _ := by rw [← hi]; ring
end Ratios
end Conductor
namespace Conductor
section Coordinates
variable {S A L γ : Type*} [CommRing S] [CommRing A] [Field L]
  [Algebra S A] [Algebra S L] [Finite γ]
  [Module.Finite S (integralClosure S L)]
theorem isIntegral_of_coordinates (f : A →ₐ[S] (γ → L))
    (hf : Injective f) {x : A} (hx : ∀ j, IsIntegral S (f x j)) :
    IsIntegral S x := by
  let z : γ → integralClosure S L := fun j => ⟨f x j, hx j⟩
  let ρ : (γ → integralClosure S L) →ₐ[S] (γ → L) :=
    AlgHom.pi fun j => (integralClosure S L).val.comp
      (Pi.evalAlgHom S (fun _ : γ => integralClosure S L) j)
  have hz : IsIntegral S z := Algebra.IsIntegral.isIntegral z
  have hr : ρ z = f x := rfl
  exact (isIntegral_algHom_iff f hf).mp (hr ▸ hz.map ρ)
end Coordinates
section UnitCoordinates
variable {Q A L γ : Type*} [Field Q] [CommRing A] [Field L]
  [Algebra Q A] [Algebra Q L] [Module.Finite Q A]
theorem isUnit_of_coordinates (f : A →ₐ[Q] (γ → L))
    (hf : Injective f) {x : A} (hx : ∀ j, f x j ≠ 0) : IsUnit x := by
  have : IsArtinianRing A := IsArtinianRing.of_finite Q A
  apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply hf
  ext j
  have h := congrFun (congrArg f hz) j
  simpa only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply,
    mul_eq_zero, hx j, or_false] using h
end UnitCoordinates
end Conductor
namespace Conductor
open scoped BigOperators
section NormalizedLattice
variable {K S Q A L ι γ : Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S] [Algebra K S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [CommRing A] [Algebra Q A] [Algebra S A] [IsScalarTower S Q A]
  [Field L] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [Algebra K L] [IsScalarTower K S L]
  [Module.Finite Q A] [FiniteDimensional Q L] [IsSeparable Q L]
  [Fintype ι] [Finite γ]
include K in
theorem exists_normalizing_lattice_element (f : A →ₐ[Q] (γ → L))
    (hf : Injective f) (l : ι → A)
    (hl : ∀ j, ∃ i, f (l i) j ≠ 0) :
    ∃ u : Aˣ, (u : A) ∈ Submodule.span S (range l) ∧
      ∀ x ∈ Submodule.span S (range l), IsIntegral S ((↑u⁻¹ : A) * x) := by
  classical
  let O := integralClosure S L
  have : Module.Finite S O := IsIntegralClosure.finite S Q L O
  have : IsPrincipalIdealRing O := integralClosure_isPrincipalIdealRing (Q := Q)
  have : Finite (MaximalSpectrum O) := finite_maximalSpectrum_of_finite_local (S := S)
  have : IsFractionRing O L := IsIntegralClosure.isFractionRing_of_finite_extension S Q L O
  let : Algebra K O := ((integralClosure S L).restrictScalars K).algebra
  have : IsScalarTower K O L := of_algebraMap_eq fun x => rfl
  obtain ⟨a, ha, hrat⟩ := simultaneous_coordinate_generator (K := K) (O := O)
    (fun i j => f (l i) j) hl
  let h : A := ∑ i, algebraMap K S (a i) • l i
  have hh (j : γ) : f h j = ∑ i, algebraMap K L (a i) * f (l i) j := by
    change (f.restrictScalars S) h j = _
    simp [h, Algebra.smul_def, ← algebraMap_apply K S L]
  have hu : IsUnit h := isUnit_of_coordinates f hf (fun j => hh j ▸ ha j)
  let u := hu.unit
  have huval : (u : A) = h := hu.unit_spec
  have hmem : h ∈ Submodule.span S (range l) := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  refine ⟨u, huval.symm ▸ hmem, ?_⟩
  have hli (i : ι) : IsIntegral S ((↑u⁻¹ : A) * l i) := by
    apply isIntegral_of_coordinates (f.restrictScalars S) hf
    intro j
    obtain ⟨c, hc⟩ := hrat i j
    have he : f ((↑u⁻¹ : A) * l i) j = algebraMap O L c := by
      rw [map_mul, Pi.mul_apply, hc, ← hh j, ← huval]
      have hinv : f (↑u⁻¹ : A) j * f (u : A) j = 1 := by
        have hi := congrFun (congrArg f (Units.inv_mul u)) j
        simpa only [map_mul, map_one, Pi.mul_apply, Pi.one_apply] using hi
      calc
        f (↑u⁻¹ : A) j * (algebraMap O L c * f (u : A) j) =
          algebraMap O L c * (f (↑u⁻¹ : A) j * f (u : A) j) := by ring
        _ = algebraMap O L c := by rw [hinv, mul_one]
    change IsIntegral S (f ((↑u⁻¹ : A) * l i) j)
    rw [he]
    exact c.property
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hli i
  | zero => simpa using (isIntegral_zero : IsIntegral S (0 : A))
  | add x y _ _ hx hy => simpa only [mul_add] using hx.add hy
  | smul s x _ hx =>
    simpa only [mul_smul_comm] using hx.smul s
end NormalizedLattice
end Conductor
namespace Conductor
open Polynomial Matrix Module
section MatrixGenerators
variable {K S Q ι : Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S] [Algebra K S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Fintype ι] [DecidableEq ι]
include K in
theorem exists_normalizing_matrix_generators (T : SquareMatrix ι S)
    (hsep : (T.charpoly.map (algebraMap S Q)).Separable) :
    ∃ (l : ι → AdjoinRoot (T.charpoly.map (algebraMap S Q)))
      (u : (AdjoinRoot (T.charpoly.map (algebraMap S Q)))ˣ),
      (∀ j, genericBaseChange (Q := Q) T.charpoly (root T.charpoly) * l j =
        ∑ i, algebraMap S (AdjoinRoot (T.charpoly.map (algebraMap S Q))) (T i j) * l i) ∧
      (u : AdjoinRoot (T.charpoly.map (algebraMap S Q))) ∈
        Submodule.span S (range l) ∧
      ∀ x ∈ Submodule.span S (range l), IsIntegral S ((↑u⁻¹) * x) := by
  classical
  let : Algebra K Q := ((algebraMap S Q).comp (algebraMap K S)).toAlgebra
  let : IsScalarTower K S Q := of_algebraMap_eq fun x => rfl
  have : Infinite Q := Infinite.of_injective (algebraMap K Q) (algebraMap K Q).injective
  let f := T.charpoly.map (algebraMap S Q)
  let A := AdjoinRoot f
  let L := f.SplittingField
  have : IsScalarTower K S L := of_algebraMap_eq fun x => by
    rw [algebraMap_apply K Q L, algebraMap_apply S Q L,
      algebraMap_apply K S Q]
  have : Module.Finite Q A := (T.charpoly_monic.map _).finite_adjoinRoot
  have : IsSeparable Q L := Algebra.isSeparable_of_separable_splitting_field Q L hsep
  obtain ⟨e, he⟩ : ∃ e : (ι → Q) ≃ₗ[Q] A,
      ∀ x, e ((T.map (algebraMap S Q)) *ᵥ x) = root f * e x := by
    have hs : (T.map (algebraMap S Q)).charpoly.Separable := by
      simpa only [charpoly_map] using hsep
    obtain ⟨e₀, he₀⟩ := exists_generic_matrix_equiv (T.map (algebraMap S Q)) hs
    let a := AdjoinRoot.algEquivOfEq Q (T.map (algebraMap S Q)).charpoly f
      (charpoly_map T (algebraMap S Q))
    refine ⟨e₀.trans a.toLinearEquiv, fun x => ?_⟩
    change a (e₀ _) = root f * a (e₀ x)
    rw [he₀, map_mul, show a (root (T.map (algebraMap S Q)).charpoly) =
      root f from algEquivOfEq_root (R := Q) _ _ _]
  let l : ι → A := fun i => e (Pi.single i 1)
  have hsum (x : ι → Q) : e x = ∑ i, x i • l i := by
    have hx : x = ∑ i, x i • Pi.single i (1 : Q) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, l]
  have hl (j : f.rootSet L) : ∃ i, rootEvaluation (f := f) (L := L) (l i) j ≠ 0 := by
    by_contra hn
    push Not at hn
    have h := congrFun (congrArg (rootEvaluation (f := f) (L := L)) (hsum (e.symm 1))) j
    rw [e.apply_symm_apply] at h
    simp [hn] at h
  obtain ⟨u, hu, hnorm⟩ := exists_normalizing_lattice_element (K := K) (S := S)
    (rootEvaluation (f := f) (L := L))
    (rootEvaluation_injective (T.charpoly_monic.map _) hsep (SplittingField.splits f)) l hl
  refine ⟨l, u, ?_, hu, hnorm⟩
  intro j
  have hg : genericBaseChange (Q := Q) T.charpoly (root T.charpoly) =
      root f := by
    simpa only [root, Polynomial.map_X] using
      genericBaseChange_mk (Q := Q) T.charpoly X
  rw [hg, ← he, hsum]
  apply sum_congr rfl
  intro i hi
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    Matrix.map_apply, Algebra.smul_def, ← algebraMap_apply S Q A]
  rfl
end MatrixGenerators
end Conductor
namespace Conductor
open Matrix Polynomial
section MatrixFactorization
variable {R ι : Type*} [CommRing R] [IsDomain R]
  [Fintype ι] [DecidableEq ι]
abbrev DetQuotient (M : SquareMatrix ι R) := R ⧸ span {M.det}
theorem kernel_eq_adjugate_image (M : SquareMatrix ι R) (hM : M.det ≠ 0)
    (v : ι → DetQuotient M) :
    (M.map (Ideal.Quotient.mk (span {M.det}))) *ᵥ v = 0 ↔
      ∃ w : ι → DetQuotient M,
        (M.adjugate.map (Ideal.Quotient.mk (span {M.det}))) *ᵥ w = v := by
  classical
  let π : R →+* DetQuotient M := Ideal.Quotient.mk _
  constructor
  · intro hv
    change (M.map π) *ᵥ v = 0 at hv
    obtain ⟨b, hb⟩ : ∃ b : ι → R, ∀ i, π (b i) = v i := by
      choose b hb using (fun i => Ideal.Quotient.mk_surjective (v i))
      exact ⟨b, hb⟩
    have hdiv (i : ι) : M.det ∣ (M *ᵥ b) i := by
      apply mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hm := π.map_mulVec M b i
      rw [show (π ∘ b) = v by funext j; exact hb j] at hm
      simpa only [hv, Pi.zero_apply, Function.comp_apply] using hm
    choose c hc using hdiv
    have hMc : M *ᵥ b = M.det • c := by funext i; exact hc i
    have hid : M.det • b = M.det • (M.adjugate *ᵥ c) := by
      calc
        M.det • b = M.adjugate *ᵥ (M *ᵥ b) := by
          rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
        _ = M.det • (M.adjugate *ᵥ c) := by rw [hMc, mulVec_smul]
    have hb' : M.adjugate *ᵥ c = b := by
      funext i
      exact (mul_left_cancel₀ hM (congrFun hid i)).symm
    refine ⟨π ∘ c, ?_⟩
    funext i
    change (M.adjugate.map π *ᵥ (π ∘ c)) i = v i
    rw [← π.map_mulVec, hb']
    exact hb i
  · rintro ⟨w, rfl⟩
    change (M.map π) *ᵥ ((M.adjugate.map π) *ᵥ w) = 0
    rw [mulVec_mulVec, ← Matrix.map_mul, mul_adjugate]
    have hd : π M.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (subset_span (Set.mem_singleton M.det))
    have hz : (M.det • (1 : SquareMatrix ι R)).map π = 0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hd, zero_mul,
        Matrix.zero_apply]
    rw [hz, zero_mulVec]
theorem row_kernel_eq_adjugate_image (M : SquareMatrix ι R) (hM : M.det ≠ 0)
    (v : ι → DetQuotient M) :
    v ᵥ* (M.map (Ideal.Quotient.mk (span {M.det}))) = 0 ↔
      ∃ w : ι → DetQuotient M,
        w ᵥ* (M.adjugate.map (Ideal.Quotient.mk (span {M.det}))) = v := by
  have ht := kernel_eq_adjugate_image Mᵀ (by simpa using hM)
  dsimp only [DetQuotient] at ht
  rw [det_transpose] at ht
  simp only [← adjugate_transpose, Matrix.transpose_map, mulVec_transpose] at ht
  exact ht v
end MatrixFactorization
end Conductor
namespace Conductor
open Matrix Polynomial
section
variable {S ι A : Type*} [CommRing S] [IsDomain S]
  [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra S A]
def matrixEntryIdeal {B : Type*} [CommRing B] (N : SquareMatrix ι B) : Ideal B :=
  span (range (fun ij : ι × ι => N ij.1 ij.2))
omit [Fintype ι] [DecidableEq ι] in
theorem entry_mem_matrixEntryIdeal {B : Type*} [CommRing B]
    (N : SquareMatrix ι B) (i j : ι) : N i j ∈ matrixEntryIdeal N :=
  subset_span ⟨(i,j), rfl⟩
omit [IsDomain S] in
theorem mapped_charmatrix (T : SquareMatrix ι S) :
    T.charmatrix.map (AdjoinRoot.mk T.charpoly) =
      scalar ι (root T.charpoly) -
        T.map (algebraMap S (AdjoinRoot T.charpoly)) := by
  ext i j
  simp only [charmatrix, Matrix.map_apply, Matrix.sub_apply, map_sub,
    Matrix.scalar_apply, diagonal_apply, root]
  split_ifs <;> rfl
theorem conductor_mem_adjugate_of_lattice (T : SquareMatrix ι S)
    (g : AdjoinRoot T.charpoly →ₐ[S] A) (hg : Injective g)
    (l : ι → A)
    (hl : ∀ j, g (root T.charpoly) * l j =
      ∑ i, algebraMap S A (T i j) * l i)
    (u : Aˣ) (hu : (u : A) ∈ Submodule.span S (range l))
    (hnorm : ∀ x ∈ Submodule.span S (range l), IsIntegral S ((↑u⁻¹ : A) * x))
    (a : AdjoinRoot T.charpoly)
    (ha : ∀ x : A, IsIntegral S x → ∃ b : AdjoinRoot T.charpoly,
      g b = g a * x) :
    a ∈ matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)) := by
  classical
  have hex (i : ι) : ∃ r : AdjoinRoot T.charpoly,
      g r = g a * ((↑u⁻¹ : A) * l i) :=
    ha _ (hnorm _ (Submodule.subset_span ⟨i, rfl⟩))
  choose r hr using hex
  have hrow : r ᵥ* T.charmatrix.map (AdjoinRoot.mk T.charpoly) = 0 := by
    rw [mapped_charmatrix, vecMul_sub]
    apply sub_eq_zero.mpr
    ext j
    simp only [scalar_apply]
    rw [vecMul_diagonal]
    simp only [vecMul, dotProduct]
    apply hg
    simp only [map_mul, map_sum, hr, AlgHom.commutes, Matrix.map_apply]
    calc
      (g a * ((↑u⁻¹ : A) * l j)) * g (root T.charpoly) =
          (g a * (↑u⁻¹ : A)) * (g (root T.charpoly) * l j) := by ring
      _ = (g a * (↑u⁻¹ : A)) * ∑ i, algebraMap S A (T i j) * l i := by rw [hl]
      _ = ∑ i, (g a * ((↑u⁻¹ : A) * l i)) * algebraMap S A (T i j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
  obtain ⟨w, hw⟩ := (row_kernel_eq_adjugate_image T.charmatrix T.charpoly_monic.ne_zero r).mp hrow
  have hrmem (j : ι) : r j ∈
      matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)) := by
    rw [← hw]
    exact Ideal.sum_mem _ (fun i _ =>
      Ideal.mul_mem_left _ (w i) (entry_mem_matrixEntryIdeal _ i j))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hu
  have hae : a = ∑ i, algebraMap S (AdjoinRoot T.charpoly) (c i) * r i := by
    apply hg
    simp only [map_sum, map_mul, AlgHom.commutes, hr]
    have hc' : ∑ i, algebraMap S A (c i) * l i = (u : A) := by
      simpa only [Algebra.smul_def] using hc
    calc
      g a = (g a * (↑u⁻¹ : A)) * (u : A) := by simp [mul_assoc]
      _ = (g a * (↑u⁻¹ : A)) * ∑ i, algebraMap S A (c i) * l i := by rw [hc']
      _ = ∑ i, algebraMap S A (c i) * (g a * ((↑u⁻¹ : A) * l i)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
  rw [hae]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hrmem i))
end
end Conductor
end

section
namespace Conductor
open Polynomial Matrix Module
section LocalComparison
variable {K S Q ι : Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S] [Algebra K S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Fintype ι] [DecidableEq ι]
include K in
theorem normalization_conductor_le_adjugate (T : SquareMatrix ι S)
    (hsep : (T.charpoly.map (algebraMap S Q)).Separable) :
    letI := (normalizationInclusion (Q := Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
    algebraConductor (AdjoinRoot T.charpoly)
      (integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S Q)))) ≤
      matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)) := by
  let := (normalizationInclusion (Q := Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
  obtain ⟨l, u, hl, hu, hnorm⟩ := exists_normalizing_matrix_generators (K := K) T hsep
  intro a ha
  apply conductor_mem_adjugate_of_lattice T (genericBaseChange (Q := Q) T.charpoly)
    (genericBaseChange_injective (Q := Q) T.charpoly T.charpoly_monic) l hl u hu hnorm a
  intro x hx
  obtain ⟨b, hb⟩ := ha (⟨x, hx⟩ : integralClosure S
    (AdjoinRoot (T.charpoly.map (algebraMap S Q))))
  exact ⟨b, congrArg Subtype.val hb⟩
end LocalComparison
end Conductor
namespace RootLocalization
open Polynomial
section BaseChange
variable {S U : Type*} [CommRing S] [CommRing U] [Algebra S U]
variable (f : S[X]) (g : U[X]) (hfg : f.map (algebraMap S U) = g)
def changeRoot : AdjoinRoot f →ₐ[S] AdjoinRoot g :=
  AdjoinRoot.mapAlgHom (ofId S U) f g hfg.symm.dvd
@[simp] theorem changeRoot_mk (p : S[X]) :
    changeRoot f g hfg (AdjoinRoot.mk f p) =
      AdjoinRoot.mk g (p.map (algebraMap S U)) := by
  change aeval (root g) p = _
  exact aeval_eq_of_algebra (R := S) (S := U) _ p
@[simp] theorem changeRoot_root :
    changeRoot f g hfg (root f) = root g := by
  simpa only [root, Polynomial.map_X] using changeRoot_mk f g hfg X
theorem changeRoot_injective (hf : f.Monic)
    (hSU : Injective (algebraMap S U)) :
    Injective (changeRoot f g hfg) := by
  subst g
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [changeRoot_mk, mk_eq_zero] at hz
  rw [mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hf]
  apply Polynomial.map_injective (algebraMap S U) hSU
  rw [Polynomial.map_zero, map_modByMonic _ hf,
    (modByMonic_eq_zero_iff_dvd (hf.map _)).mpr hz]
variable (M : Submonoid S) [IsLocalization M U]
theorem changeRoot_denominators (x : AdjoinRoot g) :
    ∃ s : M, ∃ b : AdjoinRoot f, s • x = changeRoot f g hfg b := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨s, hs, hp⟩ := IsLocalization.integerNormalization_spec M p
  refine ⟨⟨s, hs⟩, AdjoinRoot.mk f (IsLocalization.integerNormalization M p), ?_⟩
  rw [changeRoot_mk, hp]
  exact (map_smul (((mkₐ g).restrictScalars S).toLinearMap) s p).symm
theorem changeRoot_isLocalizedModule (hf : f.Monic) (hM : M ≤ nonZeroDivisors S) :
    IsLocalizedModule M (changeRoot f g hfg).toLinearMap where
  map_units s := by
    have h := (IsLocalization.map_units U s).map (Algebra.lsmul S S (AdjoinRoot g)).toRingHom
    convert h using 1
    ext z
    change (s : S) • z = (algebraMap S U (s : S)) • z
    exact (algebraMap_smul U (s : S) z).symm
  surj x := by
    obtain ⟨s, b, hb⟩ := changeRoot_denominators f g hfg M x
    exact ⟨⟨b,s⟩, hb⟩
  exists_of_eq h := by
    refine ⟨1, ?_⟩
    simpa only [one_smul] using
      changeRoot_injective f g hfg hf (IsLocalization.injective U hM) h
end BaseChange
end RootLocalization
namespace ConductorLocalization
section
variable {S U B C E : Type*} [CommRing S] [CommRing U] [CommRing B]
  [CommRing C] [CommRing E] [Algebra S U] [Algebra S B] [Algebra S C]
  [Algebra U C] [IsScalarTower S U C] [Algebra S E] [Algebra U E]
  [IsScalarTower S U E]
variable (M : Submonoid S) [IsLocalization M U]
include M in
theorem integral_conductor_localizes (j : B →ₐ[S] C) (g : B →ₐ[S] E)
    (q : C →ₐ[U] E) (hcomp : (q.restrictScalars S).comp j = g)
    (b : B) (hb : ∀ x : E, IsIntegral S x → ∃ a : B, g a = g b * x) :
    ∀ x : E, IsIntegral U x → ∃ a : C, q a = q (j b) * x := by
  intro x hx
  obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (M := M) x hx
  obtain ⟨a, ha⟩ := hb ((s : S) • x) hs
  obtain ⟨u, hu⟩ := IsLocalization.map_units U s
  have hu' : (u : U) = algebraMap S U (s : S) := hu
  refine ⟨(↑u⁻¹ : U) • j a, ?_⟩
  have hj (a : B) : q (j a) = g a := AlgHom.congr_fun hcomp a
  rw [map_smul, hj, ha, mul_smul_comm, ← hj b]
  rw [← algebraMap_smul U (s : S), ← hu', smul_smul]
  simp
end
end ConductorLocalization
namespace IdealLocalization
section
variable {S B C : Type*} [CommRing S] [CommRing B] [CommRing C]
  [Algebra S B] [Algebra S C]
variable (M : Submonoid S) (j : B →ₐ[S] C) [IsLocalizedModule M j.toLinearMap]
def localizedIdeal (I : Ideal B) : Ideal C where
  __ := (I.restrictScalars S).localized₀ M j.toLinearMap
  smul_mem' c _ hx := by
    obtain ⟨x,hx,s,rfl⟩ := hx
    obtain ⟨⟨y,t⟩,hy⟩ := IsLocalizedModule.surj M j.toLinearMap c
    have hy' : IsLocalizedModule.mk' j.toLinearMap y t = c :=
      IsLocalizedModule.mk'_eq_iff.mpr hy.symm
    rw [← hy', smul_eq_mul, IsLocalizedModule.mk'_mul_mk']
    exact ⟨y*x,I.mul_mem_left y hx,t*s,rfl⟩
theorem map_le_localizedIdeal (I : Ideal B) :
    I.map j.toRingHom ≤ localizedIdeal M j I := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact ⟨x,hx,1, by simp⟩
theorem map_mem_localized (I : Ideal B) (x : C)
    (hx : x ∈ I.map j.toRingHom) :
    x ∈ (I.restrictScalars S).localized₀ M j.toLinearMap :=
  map_le_localizedIdeal M j I hx
end
end IdealLocalization
namespace Conductor
open Polynomial Matrix RootLocalization
section
variable {S U ι : Type*} [CommRing S] [CommRing U] [Algebra S U]
  [Fintype ι] [DecidableEq ι]
def matrixRootChange (T : SquareMatrix ι S) :
    AdjoinRoot T.charpoly →ₐ[S] AdjoinRoot (T.map (algebraMap S U)).charpoly :=
  changeRoot T.charpoly (T.map (algebraMap S U)).charpoly (T.charpoly_map _).symm
@[simp] theorem matrixRootChange_root (T : SquareMatrix ι S) :
    matrixRootChange (U := U) T (root T.charpoly) =
      root (T.map (algebraMap S U)).charpoly := changeRoot_root ..
theorem matrixRootChange_adjugate (T : SquareMatrix ι S) :
    (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)).map
      (matrixRootChange (U := U) T) =
    (T.map (algebraMap S U)).charmatrix.adjugate.map
      (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly) := by
  have h1 : T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly) =
      (T.charmatrix.map (AdjoinRoot.mk T.charpoly)).adjugate :=
    (AdjoinRoot.mk T.charpoly).map_adjugate T.charmatrix
  have h2 : (T.charmatrix.map (AdjoinRoot.mk T.charpoly)).adjugate.map
      (matrixRootChange (U := U) T) =
      ((T.charmatrix.map (AdjoinRoot.mk T.charpoly)).map
        (matrixRootChange (U := U) T)).adjugate :=
    (matrixRootChange (U := U) T).map_adjugate _
  have h3 : (T.map (algebraMap S U)).charmatrix.adjugate.map
      (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly) =
      ((T.map (algebraMap S U)).charmatrix.map
        (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly)).adjugate :=
    (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly).map_adjugate _
  rw [h1,h2,h3]
  congr 1
  have hc (x : S) : matrixRootChange (U := U) T (AdjoinRoot.of T.charpoly x) =
      AdjoinRoot.of (T.map (algebraMap S U)).charpoly (algebraMap S U x) :=
    (matrixRootChange (U := U) T).commutes x
  ext i j
  simp only [Matrix.map_apply,charmatrix,Matrix.sub_apply,map_sub,
    Matrix.scalar_apply,diagonal_apply]
  split_ifs <;> simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_zero, AdjoinRoot.mk_X, matrixRootChange_root,
    AdjoinRoot.mk_C, hc]
omit [Fintype ι] [DecidableEq ι] in
theorem matrixEntryIdeal_map {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (N : SquareMatrix ι B) :
    (matrixEntryIdeal N).map f = matrixEntryIdeal (N.map f) := by
  rw [matrixEntryIdeal,map_span,matrixEntryIdeal]
  congr 1
  ext x
  simp only [Set.mem_image,Set.mem_range,exists_exists_eq_and,Matrix.map_apply]
theorem adjugateIdeal_baseChange (T : SquareMatrix ι S) :
    (matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))).map
      (matrixRootChange (U := U) T).toRingHom =
    matrixEntryIdeal ((T.map (algebraMap S U)).charmatrix.adjugate.map
      (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly)) := by
  rw [matrixEntryIdeal_map]
  congr 1
  exact matrixRootChange_adjugate T
end
end Conductor
namespace Conductor
open Polynomial Matrix Module RootLocalization
@[simp] theorem genericBaseChange_root {V Q : Type*} [CommRing V] [Field Q]
    [Algebra V Q] (f : V[X]) :
    genericBaseChange (Q := Q) f (root f) =
      root (f.map (algebraMap V Q)) := by
  simpa only [root, Polynomial.map_X] using genericBaseChange_mk (Q := Q) f X
section GenericTransport
variable {S U Q ι : Type*} [CommRing S] [CommRing U] [Field Q]
  [Algebra S U] [Algebra S Q] [Algebra U Q] [IsScalarTower S U Q]
  [Fintype ι] [DecidableEq ι]
theorem charpoly_map_tower (T : SquareMatrix ι S) :
    T.charpoly.map (algebraMap S Q) =
      (T.map (algebraMap S U)).charpoly.map (algebraMap U Q) := by
  rw [charpoly_map, Polynomial.map_map, ← algebraMap_eq]
def genericMatrixChange (T : SquareMatrix ι S) :
    AdjoinRoot (T.charpoly.map (algebraMap S Q)) ≃ₐ[Q]
      AdjoinRoot ((T.map (algebraMap S U)).charpoly.map (algebraMap U Q)) :=
  AdjoinRoot.algEquivOfEq Q _ _ (charpoly_map_tower T)
theorem genericMatrixChange_comp (T : SquareMatrix ι S) :
    ((genericBaseChange (Q := Q) (T.map (algebraMap S U)).charpoly).restrictScalars S).comp
      (matrixRootChange (U := U) T) =
    ((genericMatrixChange (U := U) (Q := Q) T).restrictScalars S).toAlgHom.comp
      (genericBaseChange (Q := Q) T.charpoly) := by
  apply AdjoinRoot.algHom_ext
  change genericBaseChange (Q := Q) (T.map (algebraMap S U)).charpoly
      (matrixRootChange (U := U) T (root T.charpoly)) =
    genericMatrixChange (U := U) (Q := Q) T
      (genericBaseChange (Q := Q) T.charpoly (root T.charpoly))
  rw [matrixRootChange_root,genericBaseChange_root,genericBaseChange_root]
  exact (algEquivOfEq_root _ _ _).symm
end GenericTransport
section LocalCondition
variable {K S Q ι : Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S] [Algebra K S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q] [Fintype ι] [DecidableEq ι]
include K in
theorem integral_conductor_le_adjugate_local (T : SquareMatrix ι S)
    (hsep : (T.charpoly.map (algebraMap S Q)).Separable)
    (b : AdjoinRoot T.charpoly)
    (hb : ∀ x : AdjoinRoot (T.charpoly.map (algebraMap S Q)), IsIntegral S x →
      ∃ a : AdjoinRoot T.charpoly,
        genericBaseChange (Q := Q) T.charpoly a =
          genericBaseChange (Q := Q) T.charpoly b * x) :
    b ∈ matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)) := by
  let := (normalizationInclusion (Q := Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
  apply normalization_conductor_le_adjugate (K := K) T hsep
  intro x
  obtain ⟨a,ha⟩ := hb x.val x.property
  exact ⟨a,Subtype.ext ha⟩
end LocalCondition
section GlobalComparison
variable {K S ι : Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι]
include K in
theorem normalization_conductor_le_adjugate_global (T : SquareMatrix ι S)
    (hsep : (T.charpoly.map (algebraMap S (FractionRing S))).Separable) :
    letI := (normalizationInclusion (Q := FractionRing S) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
    algebraConductor (AdjoinRoot T.charpoly)
      (integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S (FractionRing S))))) ≤
      matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)) := by
  let Q := FractionRing S
  let := (normalizationInclusion (Q := Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
  let J := matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))
  intro b hb
  let U (P : Ideal S) [P.IsMaximal] := Localization.AtPrime P
  let C (P : Ideal S) [P.IsMaximal] := AdjoinRoot (T.map (algebraMap S (U P))).charpoly
  let j (P : Ideal S) [P.IsMaximal] : AdjoinRoot T.charpoly →ₐ[S] C P :=
    matrixRootChange (U := U P) T
  have hj (P : Ideal S) [P.IsMaximal] : IsLocalizedModule P.primeCompl (j P).toLinearMap :=
    changeRoot_isLocalizedModule _ _ _ _ T.charpoly_monic P.primeCompl_le_nonZeroDivisors
  apply @Submodule.mem_of_localization_maximal S (AdjoinRoot T.charpoly) _ _ _
    C _ _ (fun P _ => (j P).toLinearMap) hj b (J.restrictScalars S)
  intro P hP
  let := hj P
  let T' := T.map (algebraMap S (U P))
  let e := (genericMatrixChange (U := U P) (Q := Q) T).restrictScalars S
  let g := e.toAlgHom.comp (genericBaseChange (Q := Q) T.charpoly)
  have hbg : ∀ x : AdjoinRoot (T'.charpoly.map (algebraMap (U P) Q)),
      IsIntegral S x → ∃ a : AdjoinRoot T.charpoly, g a = g b * x := by
    intro x hx
    obtain ⟨a,ha⟩ := hb (⟨e.symm x, IsIntegral.map e.symm.toAlgHom hx⟩ :
      integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S Q))))
    have ha0 : genericBaseChange (Q := Q) T.charpoly a =
        genericBaseChange (Q := Q) T.charpoly b * e.symm x := congrArg Subtype.val ha
    have ha' := congrArg e ha0
    refine ⟨a, ?_⟩
    simpa only [g,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,map_mul,AlgEquiv.apply_symm_apply] using ha'
  have hbP := ConductorLocalization.integral_conductor_localizes P.primeCompl (j P) g
    (genericBaseChange (Q := Q) T'.charpoly) (genericMatrixChange_comp T) b hbg
  have hsep' : (T'.charpoly.map (algebraMap (U P) Q)).Separable := by
    rw [← charpoly_map_tower T]
    exact hsep
  have hbJ := integral_conductor_le_adjugate_local (K := K) T' hsep' (j P b) hbP
  apply IdealLocalization.map_mem_localized P.primeCompl (j P) J
  rw [show j P = matrixRootChange (U := U P) T from rfl,adjugateIdeal_baseChange]
  exact hbJ
end GlobalComparison
end Conductor
namespace Conductor
open Module Polynomial
section CokernelEquiv
variable {S B A : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [CommRing B] [CommRing A] [Algebra S B] [Algebra S A] [Algebra B A]
  [IsScalarTower S B A] [NoZeroSMulDivisors S A] [Module.Finite S A]
theorem exists_conductor_cokernel_equiv
    (hi : Injective (algebraMap B A))
    (hden : ∀ x : A, ∃ s : S, s ≠ 0 ∧ ∃ b : B, s • x = algebraMap B A b)
    (lam : B →ₗ[S] S) (e : B ≃ₗ[S] Dual S B)
    (he : ∀ a b : B, e a b = lam (a*b)) :
    Nonempty ((B ⧸ (algebraConductor B A).restrictScalars S) ≃ₗ[S]
      (A ⧸ LinearMap.range (toAlgHom S B A).toLinearMap)) := by
  classical
  let i : B →ₗ[S] A := (toAlgHom S B A).toLinearMap
  have hr : Submodule.map e.toLinearMap ((algebraConductor B A).restrictScalars S) =
      LinearMap.range i.dualMap := by
    ext ℓ
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨L, hL⟩ := (in_dual_restriction_image_iff hi hden lam e he a).mpr ha
      refine ⟨L, ?_⟩
      ext b
      exact (hL b).trans (he a b).symm
    · rintro ⟨L, rfl⟩
      refine ⟨e.symm (i.dualMap L), ?_, by simp⟩
      apply (in_dual_restriction_image_iff hi hden lam e he _).mp
      refine ⟨L, ?_⟩
      intro b
      rw [← he, e.apply_symm_apply]
      rfl
  let eqv := Submodule.Quotient.equiv _ _ e hr
  obtain ⟨d⟩ := exists_dual_cokernel_equiv (Module.Free.chooseBasis S A) i hi
    (finrank_eq_of_denominators hi hden)
  exact ⟨eqv.trans d.symm⟩
end CokernelEquiv
section NormalizationCokernel
variable {S Q : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
variable {f : S[X]} (hf : f.Monic)
theorem exists_normalization_conductor_cokernel_equiv
    (hsep : (f.map (algebraMap S Q)).Separable) :
    letI := (normalizationInclusion (Q := Q) f hf).toRingHom.toAlgebra
    Nonempty ((AdjoinRoot f ⧸ (algebraConductor (AdjoinRoot f) (integralClosure S (AdjoinRoot (f.map (algebraMap S Q))))).restrictScalars S) ≃ₗ[S]
      ((integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))) ⧸ LinearMap.range (normalizationInclusion (Q := Q) f hf).toLinearMap)) := by
  let := (normalizationInclusion (Q := Q) f hf).toRingHom.toAlgebra
  have : Module.Finite S (integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))) := finite_integralClosure_adjoinRoot (hf.map _) hsep
  have : NoZeroSMulDivisors S (integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))) := normalization_torsionFree (f := f)
  exact exists_conductor_cokernel_equiv
    (normalizationInclusion_injective (Q := Q) f hf)
    (normalizationInclusion_denominators (Q := Q) f hf)
    (topRemainderCoefficient hf) (coefficientPairingEquiv hf) (coefficientPairingEquiv_apply hf)
end NormalizationCokernel
end Conductor
namespace Conductor
open Polynomial Module Matrix
section ScalarLength
variable {K S ι : Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι]
theorem normalization_adjugate_length_global (T : SquareMatrix ι S)
    (hsep : (T.charpoly.map (algebraMap S (FractionRing S))).Separable) :
    let R := integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S (FractionRing S))))
    Module.length K (AdjoinRoot T.charpoly ⧸
      (matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))).restrictScalars S) ≤
    Module.length K (R ⧸ LinearMap.range
      (normalizationInclusion (Q := FractionRing S) T.charpoly T.charpoly_monic).toLinearMap) := by
  let Q := FractionRing S
  let R := integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S Q)))
  let := (normalizationInclusion (Q := Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
  let c := (algebraConductor (AdjoinRoot T.charpoly) R).restrictScalars S
  let J := (matrixEntryIdeal
    (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))).restrictScalars S
  have h : c ≤ J := normalization_conductor_le_adjugate_global (K := K) T hsep
  obtain ⟨e⟩ := exists_normalization_conductor_cokernel_equiv T.charpoly_monic hsep
  calc
    _ ≤ Module.length K (AdjoinRoot T.charpoly ⧸ c) :=
      length_le_of_surjective ((Submodule.factor h).restrictScalars K)
        (Submodule.factor_surjective h)
    _ = _ := (e.restrictScalars K).length_eq
end ScalarLength
end Conductor
end

section
namespace AdjugateAlgebra
open Matrix Polynomial
section Commutator
variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
theorem trace_commutator_adjugate (M Y : SquareMatrix ι K) :
    ((M * Y - Y * M) * M.adjugate).trace = 0 := by
  rw [sub_mul, trace_sub, Matrix.trace_mul_cycle M Y M.adjugate,
    Matrix.adjugate_mul, Matrix.mul_assoc Y M M.adjugate, Matrix.mul_adjugate]
  simp
theorem trace_commutator_adjugate_scalar (A Y : SquareMatrix ι K) (s : K) :
    ((A * Y - Y * A) * (s • (1 : SquareMatrix ι K) + A).adjugate).trace = 0 := by
  have he : (s • (1 : SquareMatrix ι K) + A) * Y - Y * (s • 1 + A) =
      A * Y - Y * A := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    abel
  rw [← he]
  exact trace_commutator_adjugate _ _
end Commutator
section DiagonalCommutator
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
theorem exists_diagonal_commutator (θ : ι → K) (hθ : Injective θ)
    (Y : SquareMatrix ι K) (hY : ∀ i, Y i i = 0) :
    ∃ Z : SquareMatrix ι K, diagonal θ * Z - Z * diagonal θ = Y := by
  let Z : SquareMatrix ι K := fun i j => Y i j / (θ i - θ j)
  refine ⟨Z, ?_⟩
  ext i j
  simp only [Matrix.sub_apply]
  rw [Matrix.diagonal_mul θ Z i j, Matrix.mul_diagonal θ Z i j]
  dsimp only [Z]
  by_cases hij : i = j
  · subst j
    simp [hY]
  · have hne : θ i - θ j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hθ h))
    field_simp
end DiagonalCommutator
section PolynomialAdjugate
variable {R : Type*} [CommRing R] {k : ℕ}
theorem natDegree_adjugate_linear_le
    (A B : Matrix (Fin (k+1)) (Fin (k+1)) R) (i j : Fin (k+1)) :
    (((X : R[X]) • A.map C + B.map C).adjugate i j).natDegree ≤ k := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsub : ((X : R[X]) • A.map C + B.map C).submatrix j.succAbove i.succAbove =
      (X : R[X]) • (A.submatrix j.succAbove i.succAbove).map C +
        (B.submatrix j.succAbove i.succAbove).map C := by ext; rfl
  rw [hsub]
  calc
    _ ≤ ((-1 : R[X]) ^ (↑j + ↑i)).natDegree +
        ((X : R[X]) • (A.submatrix j.succAbove i.succAbove).map C +
        (B.submatrix j.succAbove i.succAbove).map C).det.natDegree := natDegree_mul_le
    _ ≤ 0 + k := by
      gcongr
      · rw [show (-1 : R[X]) ^ (↑j + ↑i) = C ((-1 : R) ^ (↑j + ↑i)) by simp]
        simp only [natDegree_C, le_refl]
      · simpa using natDegree_det_X_add_C_le
          (A.submatrix j.succAbove i.succAbove) (B.submatrix j.succAbove i.succAbove)
    _ = k := zero_add _
theorem coeff_adjugate_linear
    (A B : Matrix (Fin (k+1)) (Fin (k+1)) R) (i j : Fin (k+1)) :
    (((X : R[X]) • A.map C + B.map C).adjugate i j).coeff k = A.adjugate i j := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsub : ((X : R[X]) • A.map C + B.map C).submatrix j.succAbove i.succAbove =
      (X : R[X]) • (A.submatrix j.succAbove i.succAbove).map C +
        (B.submatrix j.succAbove i.succAbove).map C := by ext; rfl
  rw [hsub, show (-1 : R[X]) ^ (↑j + ↑i) = C ((-1 : R) ^ (↑j + ↑i)) by simp]
  rw [coeff_C_mul]
  congr 1
  simpa using coeff_det_X_add_C_card
    (A.submatrix j.succAbove i.succAbove) (B.submatrix j.succAbove i.succAbove)
end PolynomialAdjugate
section Slope
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
def spectralSlope (θ : ι → K) : SquareMatrix ι K[X] :=
  diagonal (fun i => X + C (θ i))
theorem diagonal_zero_of_trace_slope (θ : ι → K) (hθ : Injective θ)
    (Y : SquareMatrix ι K)
    (h : (Y.map C * (spectralSlope θ).adjugate).trace = 0) : ∀ i, Y i i = 0 := by
  intro i
  have he := congrArg (Polynomial.eval (-θ i)) h
  simp only [spectralSlope, Matrix.adjugate_diagonal, trace,
    diag_apply, Matrix.mul_diagonal, Matrix.map_apply,
    eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, eval_zero] at he
  have heq : (∑ j : ι, Y j j * ∏ l ∈ univ.erase j, (-θ i + θ l)) =
      Y i i * ∏ l ∈ univ.erase i, (-θ i + θ l) := by
    apply sum_eq_single i
    · intro j _ hji
      have hf : (∏ l ∈ univ.erase j, (-θ i + θ l)) = 0 := by
        apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hji, mem_univ i⟩)
        simp
      simp [hf]
    · simp
  rw [heq] at he
  have hp : (∏ l ∈ univ.erase i, (-θ i + θ l)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    intro hz
    apply hji
    apply hθ
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hz)
  exact (mul_eq_zero.mp he).resolve_right hp
end Slope
section Scaling
variable {K : Type*} [Field K] {k : ℕ}
def pencilBase (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) :
    Matrix (Fin (k+1)) (Fin (k+1)) K[X] :=
  (X : K[X]) • (diagonal θ).map C + A.map C
def scaledPencil (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) :
    Matrix (Fin (k+1)) (Fin (k+1)) K[X][X] :=
  (X : K[X][X]) • (spectralSlope θ).map C + (A.map C).map C
def liftCoefficients : K[X] →+* K[X][X] := Polynomial.mapRingHom C
def scaledTrace (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y : Matrix (Fin (k+1)) (Fin (k+1)) K[X]) : K[X][X] :=
  (Y.map liftCoefficients * (scaledPencil θ A).adjugate).trace
 theorem scaledPencil_eq (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) :
    scaledPencil θ A = (C (X : K[X]) * (X : K[X][X])) • (1 : Matrix (Fin (k+1)) (Fin (k+1)) K[X][X]) +
      (pencilBase θ A).map liftCoefficients := by
  apply Matrix.ext
  intro i j
  simp only [scaledPencil, pencilBase, spectralSlope, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, diagonal_apply, Matrix.one_apply,
    liftCoefficients, map_add]
  (split_ifs <;> simp [Polynomial.mapRingHom]); ring
theorem scaledTrace_commutator (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Z : Matrix (Fin (k+1)) (Fin (k+1)) K[X]) :
    scaledTrace θ A (pencilBase θ A * Z - Z * pencilBase θ A) = 0 := by
  unfold scaledTrace
  rw [scaledPencil_eq]
  have hm : (pencilBase θ A * Z - Z * pencilBase θ A).map liftCoefficients =
      (pencilBase θ A).map liftCoefficients * Z.map liftCoefficients -
        Z.map liftCoefficients * (pencilBase θ A).map liftCoefficients := by
    change (liftCoefficients (K := K)).mapMatrix _ = _
    rw [map_sub, map_mul, map_mul]
    rfl
  rw [hm]
  exact trace_commutator_adjugate_scalar _ _ _
theorem coeff_scaledTrace_top (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y : Matrix (Fin (k+1)) (Fin (k+1)) K[X]) (d : ℕ)
    (hY : ∀ i j, (Y i j).natDegree ≤ d) :
    (scaledTrace θ A Y).coeff (d+k) =
      (Y.map (fun p => C (p.coeff d)) * (spectralSlope θ).adjugate).trace := by
  simp only [scaledTrace, trace, diag_apply, Matrix.mul_apply,
    Matrix.map_apply, finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change (Polynomial.map C (Y i j) *
    ((X : K[X][X]) • (spectralSlope θ).map C + (A.map C).map C).adjugate j i).coeff (d+k) = _
  rw [coeff_mul_add_eq_of_natDegree_le
    ((natDegree_map_le).trans (hY i j))
    (natDegree_adjugate_linear_le (spectralSlope θ) (A.map C) j i)]
  simp only [coeff_map]
  rw [coeff_adjugate_linear]
theorem diagonal_top_zero (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y : Matrix (Fin (k+1)) (Fin (k+1)) K[X]) (d : ℕ) (hd : 0<d)
    (hY : ∀ i j, (Y i j).natDegree ≤ d)
    (hT : (scaledTrace θ A Y).natDegree ≤ k) :
    ∀ i, (Y i i).coeff d = 0 := by
  have hh := coeff_eq_zero_of_natDegree_lt (hT.trans_lt (by omega : k < d+k))
  rw [coeff_scaledTrace_top θ A Y d hY] at hh
  exact diagonal_zero_of_trace_slope θ hθ
    (Y.map (fun p => p.coeff d)) hh
theorem scaledTrace_sub (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y Z : Matrix (Fin (k+1)) (Fin (k+1)) K[X]) :
    scaledTrace θ A (Y-Z) = scaledTrace θ A Y - scaledTrace θ A Z := by
  unfold scaledTrace
  have hm : (Y-Z).map liftCoefficients = Y.map liftCoefficients - Z.map liftCoefficients :=
    (liftCoefficients (K := K)).mapMatrix.map_sub Y Z
  rw [hm, sub_mul, trace_sub]
theorem pencil_commutator_expand (θ : Fin (k+1) → K)
    (A Z : Matrix (Fin (k+1)) (Fin (k+1)) K) (d : ℕ) :
    pencilBase θ A * ((X : K[X])^d • Z.map C) -
      ((X : K[X])^d • Z.map C) * pencilBase θ A =
      (X : K[X])^(d+1) • (diagonal θ * Z - Z * diagonal θ).map C +
        (X : K[X])^d • (A * Z - Z * A).map C := by
  simp only [pencilBase, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.map_sub C (map_sub C), Matrix.map_mul, smul_sub, pow_succ]
  rw [mul_comm X (X^d)]
  module
theorem exists_lower_multiplier (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y : Matrix (Fin (k+1)) (Fin (k+1)) K[X]) (d : ℕ)
    (hY : ∀ i j, (Y i j).natDegree ≤ d+1)
    (hT : (scaledTrace θ A Y).natDegree ≤ k) :
    ∃ Y' : Matrix (Fin (k+1)) (Fin (k+1)) K[X],
      (∀ i j, (Y' i j).natDegree ≤ d) ∧ scaledTrace θ A Y' = scaledTrace θ A Y := by
  let Ytop : Matrix (Fin (k+1)) (Fin (k+1)) K := Y.map (fun p => p.coeff (d+1))
  have hz : ∀ i, Ytop i i = 0 := diagonal_top_zero θ hθ A Y (d+1) (by omega) hY hT
  obtain ⟨Z, hZ⟩ := exists_diagonal_commutator θ hθ Ytop hz
  let W := pencilBase θ A * ((X : K[X])^d • Z.map C) -
    ((X : K[X])^d • Z.map C) * pencilBase θ A
  refine ⟨Y-W, ?_, ?_⟩
  · intro i j
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have hW : W = (X : K[X])^(d+1) • Ytop.map C +
        (X : K[X])^d • (A * Z - Z * A).map C := by
      dsimp [W]
      rw [pencil_commutator_expand, hZ]
    rw [Matrix.sub_apply, coeff_sub, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      coeff_add, mul_comm (_^_) (C _), coeff_C_mul, coeff_X_pow]
    by_cases hnd : n = d+1
    · subst n
      simp [Ytop]
    · have hlt : d+1 < n := by omega
      rw [coeff_eq_zero_of_natDegree_lt ((hY i j).trans_lt hlt)]
      simp [hnd, show n≠d by omega]
  · rw [scaledTrace_sub]
    have hzero : scaledTrace θ A W = 0 := scaledTrace_commutator θ A _
    rw [hzero, sub_zero]
theorem exists_constant_multiplier_of_bounded_scaledTrace
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y : Matrix (Fin (k+1)) (Fin (k+1)) K[X]) (d : ℕ)
    (hY : ∀ i j, (Y i j).natDegree ≤ d)
    (hT : (scaledTrace θ A Y).natDegree ≤ k) :
    ∃ Y₀ : Matrix (Fin (k+1)) (Fin (k+1)) K,
      scaledTrace θ A (Y₀.map C) = scaledTrace θ A Y := by
  induction d generalizing Y with
  | zero =>
      refine ⟨Y.map (fun p => p.coeff 0), ?_⟩
      have he : (Y.map (fun p => p.coeff 0)).map C = Y := by
        apply Matrix.ext
        intro i j
        exact (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hY i j))).symm
      rw [he]
  | succ d ih =>
      obtain ⟨Y', hY', he⟩ := exists_lower_multiplier θ hθ A Y d hY hT
      have hT' : (scaledTrace θ A Y').natDegree ≤ k := by rw [he]; exact hT
      obtain ⟨Y₀, hY₀⟩ := ih Y' hY' hT'
      exact ⟨Y₀, hY₀.trans he⟩
end Scaling
section OuterVariableReduction
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
def pencilMatrix (A : SquareMatrix ι R) : SquareMatrix ι R[X] :=
  (X : R[X]) • (1 : SquareMatrix ι R[X]) + A.map C
def adjTrace (A Y : SquareMatrix ι R) : R[X] :=
  (Y.map C * (pencilMatrix A).adjugate).trace
@[simp] theorem adjTrace_zero (A : SquareMatrix ι R) : adjTrace A 0 = 0 := by
  simp [adjTrace]
theorem adjTrace_add (A Y Z : SquareMatrix ι R) :
    adjTrace A (Y+Z) = adjTrace A Y + adjTrace A Z := by
  have hm : (Y+Z).map C = Y.map C + Z.map C := C.mapMatrix.map_add Y Z
  simp only [adjTrace, hm, add_mul, trace_add]
theorem adjTrace_neg (A Y : SquareMatrix ι R) : adjTrace A (-Y) = -adjTrace A Y := by
  have hm : (-Y).map C = -Y.map C := C.mapMatrix.map_neg Y
  simp only [adjTrace, hm, neg_mul, Matrix.trace_neg]
theorem adjTrace_smul (A Y : SquareMatrix ι R) (a : R) :
    adjTrace A (a • Y) = C a * adjTrace A Y := by
  have hm : (a • Y).map C = C a • Y.map C := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  simp only [adjTrace, hm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
theorem X_mul_adjTrace (A Y : SquareMatrix ι R) :
    X * adjTrace A Y = adjTrace A (-(Y*A)) + C Y.trace * (pencilMatrix A).det := by
  have hM : (X : R[X]) • (pencilMatrix A).adjugate =
      (pencilMatrix A).det • (1 : SquareMatrix ι R[X]) -
        A.map C * (pencilMatrix A).adjugate := by
    have he := Matrix.mul_adjugate (pencilMatrix A)
    conv_lhs at he => rw [pencilMatrix, add_mul, Matrix.smul_mul, one_mul]
    exact eq_sub_of_add_eq he
  calc
    _ = (Y.map C * ((X : R[X]) • (pencilMatrix A).adjugate)).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rfl
    _ = (Y.map C * ((pencilMatrix A).det • 1 -
        A.map C * (pencilMatrix A).adjugate)).trace := by rw [hM]
    _ = _ := by
      rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, mul_one,
        Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
        ← Matrix.map_mul, adjTrace_neg]
      have ht : (Y.map C).trace = C Y.trace := (AddMonoidHom.map_trace (C : R →+* R[X]) Y).symm
      rw [ht]
      dsimp only [adjTrace]
      ring
def HasAdjugateNormalForm (A : SquareMatrix ι R) (P : R[X]) : Prop :=
  ∃ (Y : SquareMatrix ι R) (H : R[X]), P = adjTrace A Y + H * (pencilMatrix A).det
namespace HasAdjugateNormalForm
variable {A : SquareMatrix ι R} {P Q : R[X]}
theorem zero : HasAdjugateNormalForm A 0 := by
  exact ⟨0, 0, by simp⟩
theorem add (hP : HasAdjugateNormalForm A P) (hQ : HasAdjugateNormalForm A Q) :
    HasAdjugateNormalForm A (P+Q) := by
  obtain ⟨Y,H,rfl⟩ := hP
  obtain ⟨Z,J,rfl⟩ := hQ
  refine ⟨Y+Z,H+J,?_⟩
  rw [adjTrace_add]
  ring
theorem C_mul (hP : HasAdjugateNormalForm A P) (a : R) :
    HasAdjugateNormalForm A (C a * P) := by
  obtain ⟨Y,H,rfl⟩ := hP
  refine ⟨a • Y, C a * H, ?_⟩
  rw [adjTrace_smul]
  ring
theorem X_mul (hP : HasAdjugateNormalForm A P) :
    HasAdjugateNormalForm A (X*P) := by
  obtain ⟨Y,H,rfl⟩ := hP
  refine ⟨-(Y*A), C Y.trace + X*H, ?_⟩
  rw [mul_add, X_mul_adjTrace]
  ring
theorem mul (hP : HasAdjugateNormalForm A P) (f : R[X]) :
    HasAdjugateNormalForm A (f*P) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa only [add_mul] using hf.add hg
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, mul_assoc]
      apply HasAdjugateNormalForm.C_mul
      induction n with
      | zero => simpa using hP
      | succ n ih => simpa only [pow_succ', mul_assoc] using ih.X_mul
end HasAdjugateNormalForm
def cofactorIdeal (A : SquareMatrix ι R) : Ideal R[X] :=
  span (range fun ij : ι × ι => (pencilMatrix A).adjugate ij.1 ij.2)
theorem normalForm_of_mem_cofactorIdeal (A : SquareMatrix ι R) (P : R[X])
    (hP : P ∈ cofactorIdeal A) : HasAdjugateNormalForm A P := by
  let J : Ideal R[X] :=
    { carrier := {P | HasAdjugateNormalForm A P}
      zero_mem' := HasAdjugateNormalForm.zero, add_mem' := fun h h' => h.add h'
      smul_mem' := fun f _ h => h.mul f }
  have hle : cofactorIdeal A ≤ J := by
    apply span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    change HasAdjugateNormalForm A ((pencilMatrix A).adjugate i j)
    refine ⟨Matrix.single j i 1, 0, ?_⟩
    simp [adjTrace, Matrix.map_single, Matrix.trace_single_mul]
  exact hle hP
end OuterVariableReduction
section DegreeNormalForm
variable {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
omit [IsDomain R] in
theorem natDegree_adjTrace_le
    (A Y : Matrix (Fin (k+1)) (Fin (k+1)) R) :
    (adjTrace A Y).natDegree ≤ k := by
  unfold adjTrace
  change (∑ i, (Y.map C * (pencilMatrix A).adjugate) i i).natDegree ≤ k
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply le_trans (natDegree_C_mul_le _ _)
  have hm : (1 : Matrix (Fin (k+1)) (Fin (k+1)) R).map C = 1 := by
    exact C.mapMatrix.map_one
  simpa only [pencilMatrix, hm] using natDegree_adjugate_linear_le (1 : Matrix (Fin (k+1)) (Fin (k+1)) R) A j i
theorem natDegree_det_pencilMatrix
    (A : Matrix (Fin (k+1)) (Fin (k+1)) R) :
    (pencilMatrix A).det.natDegree = k+1 := by
  have hm : (1 : Matrix (Fin (k+1)) (Fin (k+1)) R).map C = 1 := C.mapMatrix.map_one
  have hc : (pencilMatrix A).det.coeff (k+1) = 1 := by
    simpa only [pencilMatrix, hm, card_fin, Matrix.det_one] using
      coeff_det_X_add_C_card (1 : Matrix (Fin (k+1)) (Fin (k+1)) R) A
  apply le_antisymm
  · simpa only [pencilMatrix, hm, card_fin] using
      natDegree_det_X_add_C_le (1 : Matrix (Fin (k+1)) (Fin (k+1)) R) A
  · exact le_natDegree_of_ne_zero (hc ▸ one_ne_zero)
theorem exists_multiplier_of_mem_cofactorIdeal
    (A : Matrix (Fin (k+1)) (Fin (k+1)) R) (P : R[X])
    (hP : P ∈ cofactorIdeal A) (hdeg : P.natDegree ≤ k) :
    ∃ Y : Matrix (Fin (k+1)) (Fin (k+1)) R, P = adjTrace A Y := by
  obtain ⟨Y,H,h⟩ := normalForm_of_mem_cofactorIdeal A P hP
  have hH : H = 0 := by
    by_contra hn
    have hF : (pencilMatrix A).det ≠ 0 := by
      intro hzero
      have := natDegree_det_pencilMatrix A
      simp only [hzero, natDegree_zero] at this
      omega
    have hd : (H*(pencilMatrix A).det).natDegree ≤ k := by
      have he : H*(pencilMatrix A).det = P - adjTrace A Y := by rw [h]; ring
      rw [he]
      exact le_trans (natDegree_sub_le _ _) (max_le hdeg (natDegree_adjTrace_le A Y))
    rw [natDegree_mul hn hF, natDegree_det_pencilMatrix] at hd
    omega
  refine ⟨Y, ?_⟩
  simpa only [hH, zero_mul, add_zero] using h
end DegreeNormalForm
section BivariateScaling
variable {K : Type*} [Field K] {k : ℕ}
def scaleHom : K[X][X] →+* K[X][X] :=
  Bivariate.swap.toRingHom.comp (compRingHom (C X * X))
@[simp] theorem scaleHom_C (p : K[X]) : scaleHom (C p) = liftCoefficients p := by
  simp [scaleHom, Bivariate.swap_C, liftCoefficients]
@[simp] theorem scaleHom_X : scaleHom (X : K[X][X]) = C X * X := by
  change Bivariate.swap ((X : K[X][X]).comp (C X * X)) = _
  rw [X_comp, map_mul, Bivariate.swap_X, Bivariate.swap_Y, mul_comm]
theorem scaleHom_injective : Injective (scaleHom (K := K)) := by
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  have hc : p.comp (C X * X) = 0 := by
    apply Bivariate.swap.injective
    change Bivariate.swap (p.comp (C X * X)) = 0 at hp
    simpa only [map_zero] using hp
  rcases comp_eq_zero_iff.mp hc with h | ⟨_, h⟩
  · exact h
  · have hn := congrArg natDegree h
    rw [natDegree_C_mul_X X X_ne_zero, natDegree_C] at hn
    omega
theorem scaleHom_pencil (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) :
    (pencilMatrix (pencilBase θ A)).map scaleHom = scaledPencil θ A := by
  rw [scaledPencil_eq]
  apply Matrix.ext
  intro i j
  simp only [pencilMatrix, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, map_add, map_mul]
  split_ifs <;> simp
set_option maxHeartbeats 1200000 in
theorem scaleHom_adjTrace (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y : Matrix (Fin (k+1)) (Fin (k+1)) K[X]) :
    scaleHom (adjTrace (pencilBase θ A) Y) = scaledTrace θ A Y := by
  unfold adjTrace scaledTrace
  have ha : (pencilMatrix (pencilBase θ A)).adjugate.map scaleHom =
      ((pencilMatrix (pencilBase θ A)).map scaleHom).adjugate :=
    RingHom.map_adjugate scaleHom _
  have hY : (Y.map (C : K[X] →+* K[X][X])).map (scaleHom (K := K)) = Y.map (liftCoefficients (K := K)) := by
    apply Matrix.ext
    intro i j
    exact scaleHom_C (Y i j)
  calc
    _ = ((Y.map C * (pencilMatrix (pencilBase θ A)).adjugate).map scaleHom).trace :=
      AddMonoidHom.map_trace scaleHom _
    _ = ((Y.map C).map scaleHom * (pencilMatrix (pencilBase θ A)).adjugate.map scaleHom).trace :=
      congrArg trace (Matrix.map_mul (f := scaleHom))
    _ = _ := by rw [hY, ha, scaleHom_pencil]
theorem exists_constant_multiplier_of_mem_cofactorIdeal
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (P : K[X][X])
    (hP : P ∈ cofactorIdeal (pencilBase θ A))
    (houter : P.natDegree ≤ k) (htotal : (scaleHom P).natDegree ≤ k) :
    ∃ Y : Matrix (Fin (k+1)) (Fin (k+1)) K,
      P = adjTrace (pencilBase θ A) (Y.map C) := by
  obtain ⟨Y, hY⟩ := exists_multiplier_of_mem_cofactorIdeal _ _ hP houter
  have hs : (scaledTrace θ A Y).natDegree ≤ k := by
    simpa only [hY, scaleHom_adjTrace] using htotal
  obtain ⟨d, hd⟩ := (finite_range (fun ij : Fin (k+1) × Fin (k+1) =>
    (Y ij.1 ij.2).natDegree)).bddAbove
  obtain ⟨Z, hZ⟩ := exists_constant_multiplier_of_bounded_scaledTrace θ hθ A Y d
    (fun i j => hd ⟨(i,j), rfl⟩) hs
  refine ⟨Z, scaleHom_injective ?_⟩
  rw [hY, scaleHom_adjTrace, scaleHom_adjTrace]
  exact hZ.symm
theorem scaleHom_monomial_monomial (a b : ℕ) (c : K) :
    scaleHom (monomial a (monomial b c)) = monomial (a+b) (monomial a c) := by
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, scaleHom_C,
    scaleHom_X, liftCoefficients, coe_mapRingHom, Polynomial.map_C, Polynomial.map_X]
  simp only [mul_pow, pow_add]
  ring
theorem coeff_scaleHom (P : K[X][X]) (d i : ℕ) :
    ((scaleHom P).coeff d).coeff i =
      if i ≤ d then (P.coeff i).coeff (d-i) else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      simp only [map_add, coeff_add, hP, hQ]
      split_ifs <;> simp
  | monomial a p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          simp only [map_add, coeff_add, hp, hq]
          split_ifs <;> simp
      | monomial b c =>
          rw [scaleHom_monomial_monomial]
          by_cases hai : a = i
          · subst a
            by_cases hib : i+b = d
            · have hi : i ≤ d := by omega
              have hb : b = d-i := by omega
              simp [hi, hb]
            · by_cases hi : i ≤ d
              · have hb : b ≠ d-i := by omega
                simp [coeff_monomial, hi, hib, hb]
              · simp [coeff_monomial, hi, hib]
          · by_cases hab : a+b = d <;> simp [coeff_monomial, hai, hab]
def TotalDegreeLE (P : K[X][X]) (d : ℕ) : Prop :=
  ∀ i j : ℕ, d < i+j → (P.coeff i).coeff j = 0
theorem TotalDegreeLE.outer {P : K[X][X]} {d : ℕ} (hP : TotalDegreeLE P d) :
    P.natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext j
  simpa only [coeff_zero] using hP i j (by omega)
theorem TotalDegreeLE.scaled {P : K[X][X]} {d : ℕ} (hP : TotalDegreeLE P d) :
    (scaleHom P).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  ext i
  rw [coeff_scaleHom]
  split_ifs with hi
  · simpa only [coeff_zero] using hP i (n-i) (by omega)
  · simp
theorem adjugate_generation
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (P : K[X][X])
    (hP : P ∈ cofactorIdeal (pencilBase θ A)) (hdeg : TotalDegreeLE P k) :
    ∃ Y : Matrix (Fin (k+1)) (Fin (k+1)) K,
      P = adjTrace (pencilBase θ A) (Y.map C) :=
  exists_constant_multiplier_of_mem_cofactorIdeal θ hθ A P hP hdeg.outer hdeg.scaled
theorem totalDegreeLE_iff_scaled_natDegree (P : K[X][X]) (d : ℕ) :
    TotalDegreeLE P d ↔ (scaleHom P).natDegree ≤ d := by
  refine ⟨TotalDegreeLE.scaled, ?_⟩
  intro hd i j hij
  have hc := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hij)
  have hh := congrArg (fun p : K[X] => p.coeff i) hc
  simpa only [coeff_scaleHom, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
    coeff_zero] using hh
theorem TotalDegreeLE.mul {P Q : K[X][X]} {d e : ℕ}
    (hP : TotalDegreeLE P d) (hQ : TotalDegreeLE Q e) :
    TotalDegreeLE (P*Q) (d+e) := by
  rw [totalDegreeLE_iff_scaled_natDegree, map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add hP.scaled hQ.scaled)
theorem TotalDegreeLE.mono {P : K[X][X]} {d e : ℕ}
    (hP : TotalDegreeLE P d) (hde : d ≤ e) : TotalDegreeLE P e :=
  fun i j hij => hP i j (hde.trans_lt hij)
theorem totalDegreeLE_monomial (a b : ℕ) (c : K) :
    TotalDegreeLE (monomial a (monomial b c)) (a+b) := by
  rw [totalDegreeLE_iff_scaled_natDegree, scaleHom_monomial_monomial]
  exact natDegree_monomial_le _
theorem coeff_adjTrace_eq_zero
    (θ : Fin (k+1) → K) (A Y : Matrix (Fin (k+1)) (Fin (k+1)) K) (q : ℕ)
    (hcrit : ∀ i j, (((pencilMatrix (pencilBase θ A)).adjugate i j).coeff q).coeff q = 0) :
    ((adjTrace (pencilBase θ A) (Y.map C)).coeff q).coeff q = 0 := by
  simp only [adjTrace, trace, diag_apply, Matrix.mul_apply,
    Matrix.map_apply, finsetSum_coeff, coeff_C_mul, hcrit, mul_zero,
    sum_const_zero]
theorem critical_ideal_eq_zero
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (q : ℕ) (hq : 3*q ≤ k)
    (hcrit : ∀ i j, (((pencilMatrix (pencilBase θ A)).adjugate i j).coeff q).coeff q = 0)
    {P : K[X][X]} (hP : P ∈ cofactorIdeal (pencilBase θ A))
    (hdeg : TotalDegreeLE P q) : P = 0 := by
  ext a b
  simp only [coeff_zero]
  by_cases hab : a+b ≤ q
  · have ha : a ≤ q := by omega
    have hb : b ≤ q := by omega
    let W : K[X][X] := monomial (q-a) (monomial (q-b) 1)
    have hW : TotalDegreeLE (W*P) k :=
      ((totalDegreeLE_monomial (q-a) (q-b) (1 : K)).mul hdeg).mono (by omega)
    have hWP : W*P ∈ cofactorIdeal (pencilBase θ A) :=
      Ideal.mul_mem_left _ W hP
    obtain ⟨Y, hY⟩ := adjugate_generation θ hθ A (W*P) hWP hW
    have hz : (((W*P).coeff q).coeff q) = 0 := by
      rw [hY]
      exact coeff_adjTrace_eq_zero θ A Y q hcrit
    have hca := coeff_monomial_mul P (q-a) a (monomial (q-b) (1 : K))
    have hcb := coeff_monomial_mul (P.coeff a) (q-b) b (1 : K)
    rw [Nat.add_sub_of_le ha] at hca
    rw [Nat.add_sub_of_le hb, one_mul] at hcb
    change (((monomial (q-a) (monomial (q-b) 1) * P).coeff q).coeff q) = 0 at hz
    rw [hca, hcb] at hz
    exact hz
  · exact hdeg a b (by omega)
abbrev PlaneIndex (q : ℕ) := {p : Fin (q+2) × Fin (q+2) // p.1 < p.2}
theorem card_planeIndex (q : ℕ) : card (PlaneIndex q) = (q+2).choose 2 := by
  rw [Fintype.card_subtype]
  simpa only [card_fin] using (Fintype.card_product_filter_lt (α := Fin (q+2)))
def planeMap (q : ℕ) : (PlaneIndex q → K) →ₗ[K] K[X][X] where
  toFun f := ∑ i, monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) (f i))
  map_add' f g := by simp [sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, smul_monomial]
theorem coeff_planeMap (q : ℕ) (f : PlaneIndex q → K) (i : PlaneIndex q) :
    (((planeMap q f).coeff i.val.1.val).coeff (i.val.2.val-i.val.1.val-1)) = f i := by
  classical
  simp only [planeMap, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    by_cases ha : j.val.1.val = i.val.1.val
    · have hb : j.val.2.val-j.val.1.val-1 ≠ i.val.2.val-i.val.1.val-1 := by
        intro h
        apply hji
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext ha
        · apply Fin.ext
          have hi := i.property
          have hj := j.property
          change i.val.1.val < i.val.2.val at hi
          change j.val.1.val < j.val.2.val at hj
          omega
      simp only [ha] at hb
      simp [coeff_monomial, ha, hb]
    · simp [coeff_monomial, ha]
  · simp
theorem totalDegreeLE_planeMap (q : ℕ) (f : PlaneIndex q → K) :
    TotalDegreeLE (planeMap q f) q := by
  classical
  intro a b hab
  simp only [planeMap, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  have hi := i.property
  change i.val.1.val < i.val.2.val at hi
  have hbnd := i.val.2.isLt
  by_cases ha : i.val.1.val = a
  · have hb : i.val.2.val-i.val.1.val-1 ≠ b := by omega
    simp only [ha] at hb
    simp [coeff_monomial, ha, hb]
  · simp [coeff_monomial, ha]
theorem critical_cofactor_length
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (q : ℕ) (hq : 3*q ≤ k)
    (hcrit : ∀ i j, (((pencilMatrix (pencilBase θ A)).adjugate i j).coeff q).coeff q = 0) :
    ((q+2).choose 2 : ℕ∞) ≤ Module.length K (K[X][X] ⧸ cofactorIdeal (pencilBase θ A)) := by
  classical
  let I := cofactorIdeal (pencilBase θ A)
  let f : (PlaneIndex q → K) →ₗ[K] (K[X][X] ⧸ I) :=
    (Ideal.Quotient.mkₐ K I).toLinearMap.comp (planeMap q)
  have hf : Injective f := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro P hP
    have hmem : planeMap q P ∈ cofactorIdeal (pencilBase θ A) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hP
    have hz := critical_ideal_eq_zero θ hθ A q hq hcrit hmem (totalDegreeLE_planeMap q P)
    funext i
    have hc := congrArg (fun p : K[X][X] => (p.coeff i.val.1.val).coeff
      (i.val.2.val-i.val.1.val-1)) hz
    simpa only [coeff_planeMap, coeff_zero, Pi.zero_apply] using hc
  have h := Module.length_le_of_injective (R := K) f hf
  rw [length_eq_finrank, finrank_fintype_fun_eq_card, card_planeIndex] at h
  exact h
theorem totalDegreeLE_cofactor (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (i j : Fin (k+1)) :
    TotalDegreeLE ((pencilMatrix (pencilBase θ A)).adjugate i j) k := by
  rw [totalDegreeLE_iff_scaled_natDegree]
  have ha : (pencilMatrix (pencilBase θ A)).adjugate.map scaleHom =
      ((pencilMatrix (pencilBase θ A)).map scaleHom).adjugate :=
    RingHom.map_adjugate scaleHom _
  have hh := congrArg (fun M => M i j) ha
  change scaleHom ((pencilMatrix (pencilBase θ A)).adjugate i j) = _ at hh
  rw [hh, scaleHom_pencil]
  exact natDegree_adjugate_linear_le (spectralSlope θ) (A.map C) i j
theorem TotalDegreeLE.sub {P Q : K[X][X]} {d : ℕ}
    (hP : TotalDegreeLE P d) (hQ : TotalDegreeLE Q d) : TotalDegreeLE (P-Q) d := by
  intro i j hij
  simp only [coeff_sub, hP i j hij, hQ i j hij, sub_zero]
theorem TotalDegreeLE.sum {ι : Type*} (s : Finset ι) (f : ι → K[X][X]) {d : ℕ}
    (h : ∀ i ∈ s, TotalDegreeLE (f i) d) : TotalDegreeLE (∑ i ∈ s, f i) d := by
  intro a b hab
  simp only [finsetSum_coeff]
  exact sum_eq_zero fun i hi => h i hi a b hab
def diagonalContraction (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (y : Fin (k+1) → K) : K[X][X] :=
  adjTrace (pencilBase θ A) ((diagonal y).map C)
def slopeTrace (θ : Fin (k+1) → K) (y : Fin (k+1) → K) : K[X] :=
  ((diagonal y).map C * (spectralSlope θ).adjugate).trace
theorem natDegree_adjugate_slope_le (θ : Fin (k+1) → K) (i j : Fin (k+1)) :
    ((spectralSlope θ).adjugate i j).natDegree ≤ k := by
  have hs : spectralSlope θ = (X : K[X]) •
      (1 : Matrix (Fin (k+1)) (Fin (k+1)) K).map C +
      (diagonal θ).map C := by
    ext i j
    simp only [spectralSlope, diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hs]
  exact natDegree_adjugate_linear_le 1 (diagonal θ) i j
theorem natDegree_slopeTrace_le (θ : Fin (k+1) → K) (y : Fin (k+1) → K) :
    (slopeTrace θ y).natDegree ≤ k := by
  simp only [slopeTrace, trace, diag_apply, Matrix.mul_apply,
    Matrix.map_apply]
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (natDegree_adjugate_slope_le θ j i)
def slopeCoefficientMap (θ : Fin (k+1) → K) :
    (Fin (k+1) → K) →ₗ[K] (Fin (k+1) → K) where
  toFun y i := (slopeTrace θ y).coeff i
  map_add' y z := by
    ext i
    simp [slopeTrace, trace, diag_apply, Matrix.mul_apply,
      diagonal_apply, finsetSum_coeff, coeff_C_mul, sum_add_distrib, add_mul]
  map_smul' c y := by
    ext i
    simp [slopeTrace, trace, diag_apply, Matrix.mul_apply,
      diagonal_apply, finsetSum_coeff, coeff_C_mul, mul_sum, mul_assoc]
theorem slopeCoefficientMap_injective (θ : Fin (k+1) → K) (hθ : Injective θ) :
    Injective (slopeCoefficientMap θ) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro y hy
  have hz : slopeTrace θ y = 0 := by
    ext n
    simp only [coeff_zero]
    by_cases hn : n < k+1
    · exact congrFun hy ⟨n,hn⟩
    · exact coeff_eq_zero_of_natDegree_lt ((natDegree_slopeTrace_le θ y).trans_lt (by omega))
  have h := diagonal_zero_of_trace_slope θ hθ (diagonal y) hz
  funext i
  simpa only [Matrix.diagonal_apply_eq, Pi.zero_apply] using h i
theorem exists_diagonalContraction_top (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (a : ℕ) (ha : a ≤ k) :
    ∃ y : Fin (k+1) → K,
      (scaleHom (diagonalContraction θ A y)).coeff k = monomial a 1 := by
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective (slopeCoefficientMap_injective θ hθ)
    (fun i => (monomial a (1 : K)).coeff i)
  have hs : slopeTrace θ y = monomial a 1 := by
    ext n
    by_cases hn : n < k+1
    · exact congrFun hy ⟨n,hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_slopeTrace_le θ y).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((natDegree_monomial_le (1 : K) : (monomial a (1 : K)).natDegree ≤ a).trans_lt (by omega))]
  refine ⟨y, ?_⟩
  have ht := coeff_scaledTrace_top θ A ((diagonal y).map C) 0 (by simp)
  simp only [zero_add] at ht
  rw [diagonalContraction, scaleHom_adjTrace, ht]
  convert hs using 1
  simp [slopeTrace]
theorem TotalDegreeLE.pred_of_top_zero {P : K[X][X]} {d : ℕ}
    (hd : 0 < d) (hP : TotalDegreeLE P d) (hz : (scaleHom P).coeff d = 0) :
    TotalDegreeLE P (d-1) := by
  intro a b hab
  by_cases hlt : d < a+b
  · exact hP a b hlt
  · have he : a+b = d := by omega
    have hc := congrArg (fun p : K[X] => p.coeff a) hz
    rw [coeff_scaleHom] at hc
    simpa only [show a ≤ d by omega, ↓reduceIte, show d-a = b by omega,
      coeff_zero] using hc
theorem eq_sum_bivariate (P : K[X][X]) :
    P = ∑ a ∈ P.support, ∑ b ∈ (P.coeff a).support,
      monomial a (monomial b ((P.coeff a).coeff b)) := by
  calc
    P = ∑ a ∈ P.support, monomial a (P.coeff a) := (sum_monomial_eq P).symm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [← map_sum]
      exact congrArg (monomial a) (sum_monomial_eq (P.coeff a)).symm
theorem map_mem_of_monomials {V : Type*} [AddCommGroup V] [Module K V]
    (f : K[X][X] →ₗ[K] V) (W : Submodule K V) (P : K[X][X])
    (h : ∀ a b, (P.coeff a).coeff b ≠ 0 →
      f (monomial a (monomial b ((P.coeff a).coeff b))) ∈ W) : f P ∈ W := by
  rw [eq_sum_bivariate P, map_sum]
  apply Submodule.sum_mem
  intro a ha
  rw [map_sum]
  apply Submodule.sum_mem
  intro b hb
  apply h
  exact mem_support_iff.mp hb
end BivariateScaling
end AdjugateAlgebra
end

section
namespace AdjugateAlgebra
open Matrix Polynomial
section RowNormalForm
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
def rowMultiplier (v : ι → R) : SquareMatrix ι R := fun i _ => v i
def rowPair (A : SquareMatrix ι R) (v : ι → R) : R[X] :=
  adjTrace A (rowMultiplier v)
def rowEntry (A : SquareMatrix ι R) (i : ι) : R[X] :=
  ∑ j, (pencilMatrix A).adjugate j i
def rowIdeal (A : SquareMatrix ι R) : Ideal R[X] :=
  span (range (rowEntry A))
theorem rowPair_eq_sum (A : SquareMatrix ι R) (v : ι → R) :
    rowPair A v = ∑ i, C (v i) * rowEntry A i := by
  simp only [rowPair, adjTrace, trace, diag_apply, Matrix.mul_apply,
    Matrix.map_apply, rowMultiplier, rowEntry, mul_sum]
theorem rowPair_add (A : SquareMatrix ι R) (v w : ι → R) :
    rowPair A (v+w) = rowPair A v + rowPair A w := by
  exact adjTrace_add _ _ _
theorem rowPair_smul (A : SquareMatrix ι R) (a : R) (v : ι → R) :
    rowPair A (a • v) = C a * rowPair A v := by
  exact adjTrace_smul _ _ _
theorem rowPair_zero (A : SquareMatrix ι R) : rowPair A 0 = 0 := adjTrace_zero _
theorem adjTrace_mul_comm (A Y : SquareMatrix ι R) :
    adjTrace A (Y*A) = adjTrace A (A*Y) := by
  have h := trace_commutator_adjugate_scalar (A.map C) (Y.map C) (X : R[X])
  simp only [sub_mul, trace_sub, ← Matrix.map_mul] at h
  exact (sub_eq_zero.mp h).symm
theorem X_mul_rowPair (A : SquareMatrix ι R) (v : ι → R) :
    X * rowPair A v = rowPair A (-(A.mulVec v)) +
      C (∑ i, v i) * (pencilMatrix A).det := by
  rw [rowPair, X_mul_adjTrace, adjTrace_neg, adjTrace_mul_comm]
  have h : A * rowMultiplier v = rowMultiplier (A.mulVec v) := by
    ext i j
    rfl
  rw [h]
  change -adjTrace A (rowMultiplier (A.mulVec v)) + _ = _
  rw [← adjTrace_neg]
  rfl
def HasRowNormalForm (A : SquareMatrix ι R) (P : R[X]) : Prop :=
  ∃ v : ι → R, ∃ H : R[X], P = rowPair A v + H * (pencilMatrix A).det
namespace HasRowNormalForm
variable {A : SquareMatrix ι R} {P Q : R[X]}
theorem zero : HasRowNormalForm A 0 := ⟨0, 0, by simp [rowPair_zero]⟩
theorem add (hP : HasRowNormalForm A P) (hQ : HasRowNormalForm A Q) :
    HasRowNormalForm A (P+Q) := by
  obtain ⟨v,H,rfl⟩ := hP
  obtain ⟨w,J,rfl⟩ := hQ
  exact ⟨v+w,H+J, by rw [rowPair_add]; ring⟩
theorem C_mul (hP : HasRowNormalForm A P) (a : R) :
    HasRowNormalForm A (C a * P) := by
  obtain ⟨v,H,rfl⟩ := hP
  exact ⟨a • v,C a * H, by rw [rowPair_smul]; ring⟩
theorem X_mul (hP : HasRowNormalForm A P) : HasRowNormalForm A (X*P) := by
  obtain ⟨v,H,rfl⟩ := hP
  refine ⟨-(A.mulVec v),C (∑ i, v i) + X*H, ?_⟩
  rw [mul_add, X_mul_rowPair]
  ring
theorem mul (hP : HasRowNormalForm A P) (f : R[X]) : HasRowNormalForm A (f*P) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa only [add_mul] using hf.add hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc]
    apply HasRowNormalForm.C_mul
    induction n with
    | zero => simpa using hP
    | succ n ih => simpa only [pow_succ', mul_assoc] using ih.X_mul
end HasRowNormalForm
theorem normalForm_of_mem_rowIdeal (A : SquareMatrix ι R) (P : R[X])
    (hP : P ∈ rowIdeal A) : HasRowNormalForm A P := by
  let J : Ideal R[X] :=
    { carrier := {P | HasRowNormalForm A P}
      zero_mem' := HasRowNormalForm.zero, add_mem' := fun h h' => h.add h'
      smul_mem' := fun f _ h => h.mul f }
  have hle : rowIdeal A ≤ J := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change HasRowNormalForm A (rowEntry A i)
    refine ⟨Pi.single i 1,0, ?_⟩
    simp [rowPair_eq_sum, Pi.single_apply]
  exact hle hP
end RowNormalForm
section RowDegree
variable {K : Type*} [Field K] {k : ℕ}
theorem rowPair_degree_le (A : Matrix (Fin (k+1)) (Fin (k+1)) K[X])
    (v : Fin (k+1) → K[X]) : (rowPair A v).natDegree ≤ k :=
  natDegree_adjTrace_le _ _
theorem exists_row_multiplier (A : Matrix (Fin (k+1)) (Fin (k+1)) K[X])
    (P : K[X][X]) (hP : P ∈ rowIdeal A) (hdeg : P.natDegree ≤ k) :
    ∃ v : Fin (k+1) → K[X], P = rowPair A v := by
  obtain ⟨v,H,h⟩ := normalForm_of_mem_rowIdeal A P hP
  have hH : H = 0 := by
    by_contra hn
    have hF : (pencilMatrix A).det ≠ 0 := by
      intro hz
      have := natDegree_det_pencilMatrix A
      simp only [hz, natDegree_zero] at this
      omega
    have hd : (H*(pencilMatrix A).det).natDegree ≤ k := by
      have he : H*(pencilMatrix A).det = P - rowPair A v := by rw [h]; ring
      rw [he]
      exact (natDegree_sub_le _ _).trans (max_le hdeg (rowPair_degree_le A v))
    rw [natDegree_mul hn hF, natDegree_det_pencilMatrix] at hd
    omega
  exact ⟨v, by simpa only [hH,zero_mul,add_zero] using h⟩
theorem row_multiplier_is_constant (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (v : Fin (k+1) → K[X]) (d : ℕ)
    (hv : ∀ i, (v i).natDegree ≤ d)
    (hdeg : (scaleHom (rowPair (pencilBase θ A) v)).natDegree ≤ k) :
    ∀ i, v i = C ((v i).coeff 0) := by
  have hs : (scaledTrace θ A (rowMultiplier v)).natDegree ≤ k := by
    simpa only [rowPair, scaleHom_adjTrace] using hdeg
  induction d with
  | zero =>
    intro i
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hv i))
    simpa using he
  | succ d ih =>
    apply ih
    intro i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he : n = d+1
    · subst n
      exact diagonal_top_zero θ hθ A (rowMultiplier v) (d+1) (by omega)
        (fun i _ => hv i) hs i
    · exact coeff_eq_zero_of_natDegree_lt ((hv i).trans_lt (by omega))
theorem exists_constant_row_multiplier (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (P : K[X][X])
    (hP : P ∈ rowIdeal (pencilBase θ A)) (ho : P.natDegree ≤ k)
    (ht : (scaleHom P).natDegree ≤ k) :
    ∃ v : Fin (k+1) → K, P = rowPair (pencilBase θ A) (fun i => C (v i)) := by
  obtain ⟨v,hv⟩ := exists_row_multiplier _ P hP ho
  obtain ⟨d,hd⟩ := (finite_range (fun i => (v i).natDegree)).bddAbove
  have hc := row_multiplier_is_constant θ hθ A v d (fun i => hd ⟨i,rfl⟩) (hv ▸ ht)
  exact ⟨fun i => (v i).coeff 0, hv.trans (by congr 1; funext i; exact hc i)⟩
end RowDegree
end AdjugateAlgebra
namespace AdjugateAlgebra
open Matrix Polynomial
section RowLength
variable {K : Type*} [Field K] {k : ℕ}
def rowContraction (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (v : Fin (k+1) → K) : K[X][X] :=
  rowPair (pencilBase θ A) (fun i => C (v i))
theorem rowContraction_mem (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (v : Fin (k+1) → K) :
    rowContraction θ A v ∈ rowIdeal (pencilBase θ A) := by
  rw [rowContraction, rowPair_eq_sum]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_left _ _ (subset_span ⟨i,rfl⟩)
theorem totalDegreeLE_rowEntry (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (i : Fin (k+1)) :
    TotalDegreeLE (rowEntry (pencilBase θ A) i) k := by
  exact TotalDegreeLE.sum _ _ (fun j _ => totalDegreeLE_cofactor θ A j i)
theorem totalDegreeLE_rowContraction (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (v : Fin (k+1) → K) :
    TotalDegreeLE (rowContraction θ A v) k := by
  rw [rowContraction, rowPair_eq_sum]
  apply TotalDegreeLE.sum
  intro i _
  simpa only [zero_add, monomial_zero_left] using
    (totalDegreeLE_monomial 0 0 (v i)).mul (totalDegreeLE_rowEntry θ A i)
theorem rowContraction_top (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (v : Fin (k+1) → K) :
    (scaleHom (rowContraction θ A v)).coeff k = slopeTrace θ v := by
  have ht := coeff_scaledTrace_top θ A (rowMultiplier (fun i => C (v i))) 0
    (fun _ _ => by simp [rowMultiplier])
  simp only [zero_add] at ht
  rw [rowContraction, rowPair, scaleHom_adjTrace, ht]
  simp [slopeTrace, spectralSlope, Matrix.adjugate_diagonal, trace,
    diag_apply, Matrix.mul_diagonal, Matrix.map_apply, rowMultiplier]
theorem exists_rowContraction_top (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (a : ℕ) (ha : a ≤ k) :
    ∃ v : Fin (k+1) → K,
      (scaleHom (rowContraction θ A v)).coeff k = monomial a 1 := by
  obtain ⟨v,hv⟩ := exists_diagonalContraction_top θ hθ A a ha
  refine ⟨v, ?_⟩
  rw [rowContraction_top]
  have ht := coeff_scaledTrace_top θ A ((diagonal v).map C) 0 (by simp)
  simp only [zero_add] at ht
  rw [diagonalContraction, scaleHom_adjTrace, ht] at hv
  convert hv using 1
  simp [slopeTrace]
theorem exists_lower_row_representative
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k)
    (a b : ℕ) (hab : a+b = k) :
    ∃ R : K[X][X], TotalDegreeLE R (k-1) ∧
      monomial a (monomial b 1) - R ∈ rowIdeal (pencilBase θ A) := by
  obtain ⟨v,hv⟩ := exists_rowContraction_top θ hθ A a (by omega)
  let R := monomial a (monomial b (1 : K)) - rowContraction θ A v
  refine ⟨R, ?_, ?_⟩
  · apply TotalDegreeLE.pred_of_top_zero hk
    · exact ((totalDegreeLE_monomial a b (1 : K)).mono hab.le).sub
        (totalDegreeLE_rowContraction θ A v)
    · simp only [R, map_sub, coeff_sub, scaleHom_monomial_monomial, hab,
        coeff_monomial_same, hv, sub_self]
  · simpa only [R, sub_sub_cancel] using rowContraction_mem θ A v
theorem rowIdeal_low_degree_zero (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k)
    {P : K[X][X]} (hP : P ∈ rowIdeal (pencilBase θ A))
    (hd : TotalDegreeLE P (k-1)) : P = 0 := by
  obtain ⟨v,hv⟩ := exists_constant_row_multiplier θ hθ A P hP
    (hd.outer.trans (by omega))
    (hd.scaled.trans (by omega))
  change P = rowContraction θ A v at hv
  have ht : slopeTrace θ v = 0 := by
    rw [← rowContraction_top θ A v, ← hv]
    exact coeff_eq_zero_of_natDegree_lt
      (hd.scaled.trans_lt (by omega))
  have hv0 := diagonal_zero_of_trace_slope θ hθ (diagonal v) ht
  have he : v = 0 := funext fun i => by simpa using hv0 i
  rw [hv, he]
  change rowPair (pencilBase θ A) (fun i => C ((0 : Fin (k+1) → K) i)) = 0
  convert rowPair_zero (pencilBase θ A) using 1
  congr 1
  funext i
  exact map_zero C
theorem row_quotient_spanned
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k) :
    Submodule.span K (range (fun i : PlaneIndex (k-1) =>
      (Ideal.Quotient.mkₐ K (rowIdeal (pencilBase θ A)))
        (monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1)))) = ⊤ := by
  classical
  let I := rowIdeal (pencilBase θ A)
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap
  let W := Submodule.span K (range (fun i : PlaneIndex (k-1) =>
    f (monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1))))
  have hmon : ∀ d a b : ℕ, a+b = d → ∀ c : K, f (monomial a (monomial b c)) ∈ W := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hab c
      have hscalar : monomial a (monomial b c) = c • monomial a (monomial b (1 : K)) := by
        simp only [smul_monomial, smul_eq_mul, mul_one]
      rw [hscalar, map_smul]
      apply W.smul_mem
      by_cases hd : d < k
      · let i : PlaneIndex (k-1) := ⟨(⟨a, by omega⟩, ⟨a+b+1, by omega⟩), by
          change a < a+b+1
          omega⟩
        apply Submodule.subset_span
        refine ⟨i, ?_⟩
        change f (monomial a (monomial (a+b+1-a-1) (1 : K))) = _
        rw [show a+b+1-a-1 = b by omega]
      · let α := min a k
        let β := k-α
        have hα : α ≤ a := Nat.min_le_left _ _
        have hβ : β ≤ b := by dsimp [β, α]; omega
        have hsum : α+β = k := by dsimp [β, α]; omega
        obtain ⟨R, hR, hmem⟩ := exists_lower_row_representative θ hθ A hk α β hsum
        let Q : K[X][X] := monomial (a-α) (monomial (b-β) 1)
        have heq : f (monomial a (monomial b 1)) = f (Q*R) := by
          apply sub_eq_zero.mp
          rw [← map_sub]
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          have hh := I.mul_mem_left Q hmem
          convert hh using 1
          rw [mul_sub]
          congr 1
          simp only [Q, monomial_mul_monomial, one_mul]
          rw [Nat.sub_add_cancel hα, Nat.sub_add_cancel hβ]
        rw [heq]
        apply map_mem_of_monomials f W (Q*R)
        intro u v huv
        have hde : TotalDegreeLE (Q*R) ((a-α)+(b-β)+(k-1)) :=
          (totalDegreeLE_monomial (a-α) (b-β) (1 : K)).mul hR
        have hle : u+v ≤ (a-α)+(b-β)+(k-1) := by
          by_contra hn
          exact huv (hde u v (by omega))
        exact ih (u+v) (by omega) u v rfl _
  apply top_unique
  intro x _
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply map_mem_of_monomials f W P
  intro a b _
  exact hmon (a+b) a b rfl _
theorem finite_row_quotient
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k) :
    Module.Finite K (K[X][X] ⧸ rowIdeal (pencilBase θ A)) := by
  classical
  let g := fun i : PlaneIndex (k-1) =>
    (Ideal.Quotient.mkₐ K (rowIdeal (pencilBase θ A)))
      (monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1))
  have hg := row_quotient_spanned θ hθ A hk
  change Submodule.span K (range g) = ⊤ at hg
  exact Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨range g, finite_range g, hg⟩)
theorem row_quotient_finrank (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k) :
    finrank K (K[X][X] ⧸ rowIdeal (pencilBase θ A)) = (k+1).choose 2 := by
  classical
  let I := rowIdeal (pencilBase θ A)
  let f : (PlaneIndex (k-1) → K) →ₗ[K] (K[X][X] ⧸ I) :=
    (Ideal.Quotient.mkₐ K I).toLinearMap.comp (planeMap (k-1))
  have hf : Injective f := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro v hv
    have hmem : planeMap (k-1) v ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hv
    have hz := rowIdeal_low_degree_zero θ hθ A hk hmem (totalDegreeLE_planeMap (k-1) v)
    funext i
    have hc := congrArg (fun p : K[X][X] => (p.coeff i.val.1.val).coeff
      (i.val.2.val-i.val.1.val-1)) hz
    simpa only [coeff_planeMap, coeff_zero, Pi.zero_apply] using hc
  have := finite_row_quotient θ hθ A hk
  apply le_antisymm
  · have h := finrank_le_of_span_eq_top (row_quotient_spanned θ hθ A hk)
    simpa only [card_planeIndex, show k-1+2 = k+1 by omega] using h
  · have h := LinearMap.finrank_le_finrank_of_injective hf
    rw [finrank_fintype_fun_eq_card, card_planeIndex] at h
    simpa only [show k-1+2 = k+1 by omega] using h
end RowLength
end AdjugateAlgebra
namespace AdjugateAlgebra
open Matrix Polynomial
section RowRecovery
variable {K : Type*} [Field K] {k : ℕ}
theorem rowContraction_single (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (i : Fin (k+1)) :
    rowContraction θ A (Pi.single i 1) = rowEntry (pencilBase θ A) i := by
  classical
  simp [rowContraction, rowPair_eq_sum, Pi.single_apply]
theorem rowEntry_top (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (i : Fin (k+1)) :
    (scaleHom (rowEntry (pencilBase θ A) i)).coeff k =
      slopeTrace θ (Pi.single i 1) := by
  rw [← rowContraction_single, rowContraction_top]
theorem rowPair_neg {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : SquareMatrix ι R) (v : ι → R) : rowPair A (-v) = -rowPair A v := by
  simp only [rowPair_eq_sum, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
end RowRecovery
end AdjugateAlgebra
end

section
namespace Conductor
open Matrix Polynomial
section
variable {K S ι : Type*} [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem charpoly_mem_adjugate_ideal (T : SquareMatrix ι S) :
    T.charpoly ∈ matrixEntryIdeal T.charmatrix.adjugate := by
  classical
  rw [Matrix.charpoly, det_eq_sum_mul_adjugate_row _ (Classical.arbitrary ι)]
  exact Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (entry_mem_matrixEntryIdeal _ j _)
def polynomialCofactorQuotientEquiv (T : SquareMatrix ι S) :
    (AdjoinRoot T.charpoly ⧸
      (matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))).restrictScalars S)
      ≃ₗ[K] S[X] ⧸ matrixEntryIdeal T.charmatrix.adjugate := by
  let J := matrixEntryIdeal T.charmatrix.adjugate
  have h : span {T.charpoly} ≤ J :=
    span_le.mpr fun _ hx => mem_singleton_iff.mp hx ▸ charpoly_mem_adjugate_ideal T
  let e := (DoubleQuot.quotQuotEquivQuotOfLEₐ K h).toLinearEquiv
  have hm : J.map (Ideal.Quotient.mkₐ K (span {T.charpoly})) =
      matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)) :=
    matrixEntryIdeal_map (AdjoinRoot.mk T.charpoly) T.charmatrix.adjugate
  rw [hm] at e
  letI : IsScalarTower K (AdjoinRoot T.charpoly) (AdjoinRoot T.charpoly) :=
    AdjoinRoot.isScalarTower_right T.charpoly
  let e₀ := Submodule.Quotient.restrictScalarsEquiv K
    (matrixEntryIdeal (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)))
  exact e₀.trans e
end
end Conductor
namespace PencilSeparability
open Polynomial Matrix
section Specialization
variable {R K L : Type*} [CommRing R] [Field K] [Field L]
theorem monic_generic_separable (f : R[X]) (hf : f.Monic)
    (σ : R →+* K) (φ : R →+* L) (hφ : Injective φ)
    (hs : (f.map σ).Separable) : (f.map φ).Separable := by
  let g := f.derivative
  have hσd : (f.map σ).natDegree = f.natDegree := hf.natDegree_map σ
  have hφd : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
  have hd : (g.map σ).natDegree ≤ g.natDegree := natDegree_map_le
  have hσ : σ (resultant f g) ≠ 0 := by
    rw [← resultant_map_map f g f.natDegree g.natDegree, ← hσd]
    conv_lhs => rw [show g.natDegree = (g.map σ).natDegree +
      (g.natDegree - (g.map σ).natDegree) by omega]
    rw [resultant_add_right_deg _ _ _ _ _ le_rfl]
    have hc : (f.map σ).coeff (f.map σ).natDegree = 1 := (hf.map σ).coeff_natDegree
    rw [hc, one_pow, one_mul]
    exact resultant_ne_zero _ _ (by simpa only [Separable, g, derivative_map] using hs)
  have hres : resultant f g ≠ 0 := fun h => hσ (h ▸ σ.map_zero)
  have hφg : (g.map φ).natDegree = g.natDegree := natDegree_map_eq_of_injective hφ g
  apply (isUnit_resultant_iff_isCoprime (hf.map φ)).mp
  apply isUnit_iff_ne_zero.mpr
  rw [derivative_map, hφd, hφg, resultant_map_map]
  exact fun h => hres (hφ (h.trans φ.map_zero.symm))
end Specialization
section Scaling
variable {K : Type*} [Field K]
theorem separable_comp_linear (f : K[X]) (hf : f.Separable) (a : K) (ha : a ≠ 0) :
    (f.comp (C a * X)).Separable := by
  obtain ⟨u,v,h⟩ := hf
  let p : K[X] := C a * X
  refine ⟨u.comp p, C a⁻¹ * v.comp p, ?_⟩
  have hc := congrArg (fun z : K[X] => z.comp p) h
  simp only [add_comp, mul_comp, one_comp] at hc
  have hd : derivative p = C a := by
    simp only [p, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add]
  change u.comp p * f.comp p + (C a⁻¹ * v.comp p) * derivative (f.comp p) = 1
  rw [derivative_comp, hd]
  have haC : C a⁻¹ * C a = (1 : K[X]) := by
    rw [← C_mul, inv_mul_cancel₀ ha, C_1]
  calc
    _ = u.comp p * f.comp p + (C a⁻¹ * C a) *
        (v.comp p * f.derivative.comp p) := by ring
    _ = 1 := by rw [haC, one_mul]; exact hc
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem charpoly_smul_eq_comp (A : SquareMatrix ι K) (a : K) (ha : a ≠ 0) :
    (a • A).charpoly = C (a ^ card ι) * A.charpoly.comp (C a⁻¹ * X) := by
  let φ : K[X] →+* K[X] := eval₂RingHom C (C a⁻¹ * X)
  have hm : (a • A).charmatrix = C a • A.charmatrix.map φ := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp only [charmatrix_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, φ, coe_eval₂RingHom, eval₂_sub, eval₂_X, eval₂_C, map_mul]
      have hx : C a * C a⁻¹ = (1 : K[X]) := by
        rw [← C_mul, mul_inv_cancel₀ ha, C_1]
      rw [mul_sub, ← mul_assoc, hx, one_mul]
    · simp only [charmatrix_apply, diagonal_apply_ne _ h, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, zero_sub, φ, coe_eval₂RingHom, eval₂_neg,
        eval₂_C, map_mul, mul_neg]
  rw [Matrix.charpoly, hm, Matrix.det_smul]
  have hd : (A.charmatrix.map φ).det = φ A.charpoly := (φ.map_det _).symm
  rw [hd]
  simp only [map_pow, φ, coe_eval₂RingHom, Polynomial.comp]
theorem separable_charpoly_smul (A : SquareMatrix ι K) (hA : A.charpoly.Separable)
    (a : K) (ha : a ≠ 0) : (a • A).charpoly.Separable := by
  rw [charpoly_smul_eq_comp A a ha]
  exact (separable_comp_linear A.charpoly hA a⁻¹ (inv_ne_zero ha)).unit_mul
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)))
end Scaling
section Pencil
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
theorem distinct_slope_pencil_separable (θ : ι → K) (hθ : Injective θ)
    (A : SquareMatrix ι K) :
    ((-((X : K[X]) • (diagonal θ).map C + A.map C)).charpoly.map
      (algebraMap K[X] (FractionRing K[X]))).Separable := by
  let Q := FractionRing K[X]
  let t : Q := algebraMap K[X] Q X
  have ht : Transcendental K t :=
    (transcendental_algebraMap_iff (IsFractionRing.injective K[X] Q)).mpr
      (transcendental_X K)
  have hti : Transcendental K t⁻¹ := by
    simpa only [Transcendental, IsAlgebraic.inv_iff] using ht
  let φ : K[X] →+* Q := (aeval t⁻¹).toRingHom
  have hφ : Injective φ := transcendental_iff_injective.mp hti
  let B : SquareMatrix ι K[X] := -((diagonal θ).map C + (X : K[X]) • A.map C)
  have hB : (B.charpoly.map (evalRingHom (0 : K))).Separable := by
    rw [← charpoly_map]
    have he : B.map (evalRingHom (0 : K)) = diagonal (fun i => -θ i) := by
      apply Matrix.ext
      intro i j
      by_cases h : i = j <;> simp [B, h]
    rw [he, charpoly_diagonal, separable_prod_X_sub_C_iff]
    exact fun i j hij => hθ (neg_injective hij)
  have hs := monic_generic_separable B.charpoly B.charpoly_monic
    (evalRingHom (0 : K)) φ hφ hB
  rw [← charpoly_map] at hs
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hm : (-((X : K[X]) • (diagonal θ).map C + A.map C)).map
      (algebraMap K[X] Q) = t • B.map φ := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, map_neg, map_add, map_mul, B]
    have hc (x : K) : algebraMap K[X] Q (C x) = algebraMap K Q x :=
      (algebraMap_apply K K[X] Q x).symm
    simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, aeval_X, hc]
    change -(t * algebraMap K Q ((diagonal θ) i j) + algebraMap K Q (A i j)) =
      t * -(algebraMap K Q ((diagonal θ) i j) + t⁻¹ * algebraMap K Q (A i j))
    rw [mul_neg, mul_add, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  rw [← charpoly_map, hm]
  exact separable_charpoly_smul (B.map φ) hs t ht0
end Pencil
end PencilSeparability
namespace AdjugateAlgebra
open Polynomial Matrix Conductor
section
variable {K : Type*} [Field K] [Infinite K] {k : ℕ}
theorem charmatrix_neg_eq_pencil {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (B : SquareMatrix ι R) : (-B).charmatrix = pencilMatrix B := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;>
    simp [pencilMatrix, h]
theorem cofactorIdeal_eq_matrixEntryIdeal {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (B : SquareMatrix ι R) :
    cofactorIdeal B = matrixEntryIdeal (-B).charmatrix.adjugate := by
  rw [charmatrix_neg_eq_pencil]
  rfl
theorem critical_normalization_defect
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (q : ℕ) (hq : 3*q ≤ k)
    (hcrit : ∀ i j, (((pencilMatrix (pencilBase θ A)).adjugate i j).coeff q).coeff q = 0) :
    let T := -(pencilBase θ A)
    let Q := FractionRing K[X]
    let R := integralClosure K[X] (AdjoinRoot (T.charpoly.map (algebraMap K[X] Q)))
    ((q+2).choose 2 : ℕ∞) ≤ Module.length K (R ⧸ LinearMap.range
      (normalizationInclusion (Q := Q) T.charpoly T.charpoly_monic).toLinearMap) := by
  let T := -(pencilBase θ A)
  have hs : (T.charpoly.map (algebraMap K[X] (FractionRing K[X]))).Separable :=
    PencilSeparability.distinct_slope_pencil_separable θ hθ A
  have h := critical_cofactor_length θ hθ A q hq hcrit
  rw [cofactorIdeal_eq_matrixEntryIdeal] at h
  have he := (polynomialCofactorQuotientEquiv (K := K) T).length_eq
  rw [← he] at h
  exact h.trans (normalization_adjugate_length_global (K := K) T hs)
end
end AdjugateAlgebra
end

section
namespace GradientAlgebra
open Finset
section CharacteristicTwo
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CharP R 2]
theorem permanent_eq_det (M : SquareMatrix ι R) : M.permanent = M.det := by
  rw [permanent, Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h, CharTwo.neg_eq]
end CharacteristicTwo
section Derivative
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [DecidableEq ι]
theorem derivation_prod (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih]
    simp only [smul_eq_mul, Finset.sum_insert ha, Finset.erase_insert ha,
      mul_sum]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hai : a ≠ i := by
      intro h
      exact ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai, Finset.prod_insert]
    · ring
    · exact Finset.notMem_mono (Finset.erase_subset _ _) ha
variable [Fintype ι]
theorem derivation_det_updateCol (D : Derivation R A A) (M : SquareMatrix ι A) :
    D M.det = ∑ j, (M.updateCol j (fun i => D (M i j))).det := by
  rw [Matrix.det_apply, map_sum]
  simp only [Units.smul_def, map_zsmul, derivation_prod]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  rw [Units.smul_def]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
  rw [Matrix.updateCol_self]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro i hi
  exact (Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)).symm
theorem derivation_det (D : Derivation R A A) (M : SquareMatrix ι A) :
    D M.det = ∑ j, ∑ i, M.adjugate j i * D (M i j) := by
  rw [derivation_det_updateCol]
  apply sum_congr rfl
  intro j _
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl
end Derivative
section AffinePencil
open MvPolynomial
variable {R σ : Type*} [CommRing R]
def biCoefficientPart (a b : ℕ) :
    MvPolynomial σ (Polynomial (Polynomial R)) →+ MvPolynomial σ R where
  toFun := AddMonoidAlgebra.map
    ((Polynomial.lcoeff R b).toAddMonoidHom.comp
      (Polynomial.lcoeff (Polynomial R) a).toAddMonoidHom)
  map_zero' := by ext; simp
  map_add' := AddMonoidAlgebra.map_add _
@[simp] theorem coeff_biCoefficientPart (a b : ℕ)
    (P : MvPolynomial σ (Polynomial (Polynomial R))) (d : σ →₀ ℕ) :
    (biCoefficientPart a b P).coeff d = ((P.coeff d).coeff a).coeff b := rfl
theorem biCoefficientPart_pderiv (a b : ℕ)
    (P : MvPolynomial σ (Polynomial (Polynomial R))) (i : σ) :
    biCoefficientPart a b (pderiv i P) = pderiv i (biCoefficientPart a b P) := by
  ext d
  simp only [coeff_biCoefficientPart, coeff_pderiv]
  simp only [← Nat.cast_add_one, Polynomial.coeff_mul_natCast]
@[simp] theorem biCoefficientPart_monomial (a b : ℕ) (d : σ →₀ ℕ)
    (c : Polynomial (Polynomial R)) :
    biCoefficientPart a b (monomial d c) = monomial d ((c.coeff a).coeff b) := by
  classical
  ext d'
  simp only [coeff_biCoefficientPart, coeff_monomial]
  split_ifs <;> simp_all
theorem eval_biCoefficientPart (a b : ℕ) (x : σ → R)
    (P : MvPolynomial σ (Polynomial (Polynomial R))) :
    eval x (biCoefficientPart a b P) =
      ((eval (fun i => Polynomial.C (Polynomial.C (x i))) P).coeff a).coeff b := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => simp [hp, hq]
  | monomial d c =>
    simp only [biCoefficientPart_monomial, eval_monomial]
    have hp : d.prod (fun i n => (Polynomial.C (Polynomial.C (x i))) ^ n) =
        Polynomial.C (Polynomial.C (d.prod (fun i n => x i ^ n))) := by
      simp only [Finsupp.prod, map_prod, map_pow]
    rw [hp, mul_comm c, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, mul_comm]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def genericAffinePencil (θ : ι → R) :
    SquareMatrix ι (MvPolynomial (ι × ι) (Polynomial (Polynomial R))) :=
  fun i j => C (if i = j then Polynomial.X + Polynomial.C
    (Polynomial.X * Polynomial.C (θ i)) else 0) + X (i,j)
def fixedAffinePencil (θ : ι → R) (x : SquareMatrix ι R) :
    SquareMatrix ι (Polynomial (Polynomial R)) := fun i j =>
      (if i = j then Polynomial.X + Polynomial.C
        (Polynomial.X * Polynomial.C (θ i)) else 0) + Polynomial.C (Polynomial.C (x i j))
omit [Fintype ι] in
@[simp] theorem pderiv_genericAffinePencil (θ : ι → R) (i j a b : ι) :
    pderiv (a,b) (genericAffinePencil θ i j) = if (a,b) = (i,j) then 1 else 0 := by
  classical
  simp [genericAffinePencil, pderiv_X, Pi.single_apply, eq_comm]
theorem pderiv_det_genericAffinePencil (θ : ι → R) (a b : ι) :
    pderiv (a,b) (genericAffinePencil θ).det = (genericAffinePencil θ).adjugate b a := by
  classical
  have hd := derivation_det (pderiv (a,b)) (genericAffinePencil θ)
  rw [hd]
  simp only [pderiv_genericAffinePencil, Prod.mk.injEq]
  rw [sum_eq_single b]
  · simp
  · intro j _ hj
    apply sum_eq_zero
    intro i _
    simp [Ne.symm hj]
  · simp
theorem eval_genericAffinePencil (θ : ι → R) (x : SquareMatrix ι R) :
    (eval (fun ij : ι × ι => Polynomial.C (Polynomial.C (x ij.1 ij.2)))).mapMatrix
      (genericAffinePencil θ) = fixedAffinePencil θ x := by
  ext i j
  simp [genericAffinePencil, fixedAffinePencil]
def affineSelector (θ : ι → R) (q : ℕ) : MvPolynomial (ι × ι) R :=
  biCoefficientPart q q (genericAffinePencil θ).permanent
theorem gradient_affineSelector [CharP R 2] (θ : ι → R)
    (x : SquareMatrix ι R) (q : ℕ) (a b : ι) :
    eval (fun ij : ι × ι => x ij.1 ij.2) (pderiv (a,b) (affineSelector θ q)) =
      (((fixedAffinePencil θ x).adjugate b a).coeff q).coeff q := by
  classical
  have hp := permanent_eq_det (genericAffinePencil θ)
  rw [affineSelector, hp, ← biCoefficientPart_pderiv,
    pderiv_det_genericAffinePencil, eval_biCoefficientPart]
  have h := congrArg (fun M : SquareMatrix ι (Polynomial (Polynomial R)) => M b a)
    ((eval (fun ij : ι × ι => Polynomial.C (Polynomial.C (x ij.1 ij.2)))).map_adjugate
      (genericAffinePencil θ))
  change eval (fun ij : ι × ι => Polynomial.C (Polynomial.C (x ij.1 ij.2)))
    ((genericAffinePencil θ).adjugate b a) = _ at h
  rw [h, eval_genericAffinePencil]
end AffinePencil
end GradientAlgebra
namespace Selector
open MvPolynomial
section
variable {R σ : Type*} [CommRing R]
def bivariateToNested : PlanePoly R →+* Polynomial (Polynomial R) :=
  (Polynomial.mapRingHom (uniqueAlgEquiv R (Fin 1)).toRingHom).comp
    (finSuccEquiv R 1).toRingHom
lemma bivariateToNested_coeff (P : PlanePoly R) (q : ℕ) :
    ((bivariateToNested P).coeff q).coeff q = P.coeff (countIndex q) := by
  change ((Polynomial.map (uniqueAlgEquiv R (Fin 1)).toRingHom
    (finSuccEquiv R 1 P)).coeff q).coeff q = _
  rw [Polynomial.coeff_map]
  change ((uniqueAlgEquiv R (Fin 1)) ((finSuccEquiv R 1 P).coeff q)).coeff q = _
  rw [coeff_uniqueAlgEquiv, finSuccEquiv_coeff_coeff]
  congr 1
  ext i
  fin_cases i
  · simp [countIndex]
  · change (Finsupp.cons q (Finsupp.single (0 : Fin 1) q))
      (Fin.succ (0 : Fin 1)) = q
    change (Finsupp.single (0 : Fin 1) q) 0 = q
    simp
@[simp] lemma bivariateToNested_C (r : R) :
    bivariateToNested (C r) = Polynomial.C (Polynomial.C r) := by
  simp [bivariateToNested, finSuccEquiv_apply]
@[simp] lemma bivariateToNested_X_zero :
    bivariateToNested (X (0 : Fin 2) : PlanePoly R) = Polynomial.X := by
  change Polynomial.map (uniqueAlgEquiv R (Fin 1)).toRingHom
    (finSuccEquiv R 1 (X 0)) = _
  rw [finSuccEquiv_X_zero, Polynomial.map_X]
@[simp] lemma bivariateToNested_X_one :
    bivariateToNested (X (1 : Fin 2) : PlanePoly R) =
      Polynomial.C Polynomial.X := by
  change Polynomial.map (uniqueAlgEquiv R (Fin 1)).toRingHom
    (finSuccEquiv R 1 (X (Fin.succ (0 : Fin 1)))) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  simp
lemma commAlgEquiv_coeff_coeff (P : PlanePoly (MvPolynomial σ R))
    (a : Fin 2 →₀ ℕ) (b : σ →₀ ℕ) :
    ((commAlgEquiv R (Fin 2) σ P).coeff b).coeff a = (P.coeff a).coeff b := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP,hQ]
  | monomial d c =>
    induction c using MvPolynomial.induction_on' with
    | add c e hc he => simp [map_add, hc,he]
    | monomial e c =>
      change ((AddMonoidAlgebra.commAlgEquiv R
        (AddMonoidAlgebra.single d (AddMonoidAlgebra.single e c))).coeff b).coeff a = _
      rw [AddMonoidAlgebra.commAlgEquiv_single_single]
      change ((monomial e (monomial d c)).coeff b).coeff a = _
      simp only [coeff_monomial]
      split_ifs <;> simp_all
def interchangeBivariate :
    PlanePoly (MvPolynomial σ R) →+*
      MvPolynomial σ (Polynomial (Polynomial R)) :=
  (map bivariateToNested).comp (commAlgEquiv R (Fin 2) σ).toRingHom
lemma biCoefficientPart_interchange (P : PlanePoly (MvPolynomial σ R)) (q : ℕ) :
    GradientAlgebra.biCoefficientPart q q (interchangeBivariate P) = P.coeff (countIndex q) := by
  ext d
  rw [GradientAlgebra.coeff_biCoefficientPart]
  change (((map bivariateToNested (commAlgEquiv R (Fin 2) σ P)).coeff d).coeff q).coeff q = _
  rw [coeff_map,bivariateToNested_coeff,commAlgEquiv_coeff_coeff]
@[simp] lemma interchangeBivariate_C_X (i : σ) :
    interchangeBivariate (C (X i) : PlanePoly (MvPolynomial σ R)) = X i := by
  simp [interchangeBivariate]
@[simp] lemma interchangeBivariate_C_C (r : R) :
    interchangeBivariate (C (C r) : PlanePoly (MvPolynomial σ R)) =
      C (Polynomial.C (Polynomial.C r)) := by
  simp [interchangeBivariate]
@[simp] lemma interchangeBivariate_X_zero :
    interchangeBivariate (X (0 : Fin 2) : PlanePoly (MvPolynomial σ R)) =
      C Polynomial.X := by
  simp [interchangeBivariate]
@[simp] lemma interchangeBivariate_X_one :
    interchangeBivariate (X (1 : Fin 2) : PlanePoly (MvPolynomial σ R)) =
      C (Polynomial.C (Polynomial.X : Polynomial R)) := by
  simp [interchangeBivariate]
end
lemma diagonalCoefficient_eq_affineSelector {R I : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] (θ : I → R) (q : ℕ) :
    diagonalCoefficient (Matrix.of fun i j => (X (i,j) : MvPolynomial (I×I) R))
      (fun i => C (θ i)) q = GradientAlgebra.affineSelector θ q := by
  classical
  unfold diagonalCoefficient GradientAlgebra.affineSelector
  rw [← biCoefficientPart_interchange]
  congr 1
  unfold permanent
  simp only [map_sum,map_prod]
  apply sum_congr rfl
  intro π _
  apply prod_congr rfl
  intro i _
  simp only [Matrix.add_apply,Matrix.of_apply,diagonal_apply,
    GradientAlgebra.genericAffinePencil]
  split_ifs
  · simp only [map_add,map_mul,interchangeBivariate_C_X,interchangeBivariate_X_zero,
      interchangeBivariate_C_C,interchangeBivariate_X_one]
    simp only [← map_mul,← map_add]
    rw [add_comm]
    congr 2
    rw [mul_comm]
  · simp
end Selector
end

section
namespace Selector
open MvPolynomial Polynomial Matrix
open GradientAlgebra AdjugateAlgebra Conductor
lemma fixedAffinePencil_eq_pencil {K : Type*} [Field K] {k : ℕ}
    (θ : Fin (k+1) → K) (A : Matrix (Fin (k+1)) (Fin (k+1)) K) :
    fixedAffinePencil θ A = pencilMatrix (pencilBase θ A) := by
  ext i j
  simp only [fixedAffinePencil, pencilMatrix, pencilBase, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, diagonal_apply,
    smul_eq_mul, map_add, map_mul]
  split_ifs <;> simp
  ring
theorem gradient_forces_normalization_defect {K : Type*}
    [Field K] [Infinite K] [CharP K 2] {k q : ℕ} (hq : 3*q ≤ k)
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K)
    (hcrit : ∀ ij : Fin (k+1) × Fin (k+1), MvPolynomial.eval
      (fun ab : Fin (k+1) × Fin (k+1) => A ab.1 ab.2)
      (pderiv ij (diagonalCoefficient
        (Matrix.of fun a b => (MvPolynomial.X (a,b) :
          MvPolynomial (Fin (k+1) × Fin (k+1)) K)) (fun i => MvPolynomial.C (θ i)) q)) = 0) :
    let T := -(pencilBase θ A)
    let Q := FractionRing K[X]
    let R := integralClosure K[X] (AdjoinRoot (T.charpoly.map (algebraMap K[X] Q)))
    ((q+2).choose 2 : ℕ∞) ≤ Module.length K (R ⧸ LinearMap.range
      (normalizationInclusion (Q := Q) T.charpoly T.charpoly_monic).toLinearMap) := by
  apply critical_normalization_defect θ hθ A q hq
  intro i j
  have h := hcrit (j,i)
  rw [diagonalCoefficient_eq_affineSelector, gradient_affineSelector,
    fixedAffinePencil_eq_pencil] at h
  exact h
end Selector
namespace CentralizerDimension
open Matrix MvPolynomial
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
def centralizer (A : SquareMatrix ι K) : Submodule K (SquareMatrix ι K) :=
  { carrier := {B | A * B = B * A}
    zero_mem' := by simp, add_mem' := by
      intro B C hB hC
      dsimp at hB hC ⊢
      simp only [mul_add, add_mul, hB, hC]
    smul_mem' := by
      intro c B hB
      dsimp at hB ⊢
      simp only [Matrix.mul_smul, Matrix.smul_mul, hB] }
@[simp] theorem mem_centralizer (A B : SquareMatrix ι K) :
    B ∈ centralizer A ↔ A * B = B * A := Iff.rfl
def centralizerOne (A : SquareMatrix ι K) : centralizer A :=
  ⟨1, by simp⟩
def centralizerBasis (A : SquareMatrix ι K) :
    Basis (Fin (finrank K (centralizer A))) K (centralizer A) :=
  Module.finBasis K (centralizer A)
def coordinateMatrix (A : SquareMatrix ι K) :
    SquareMatrix ι (MvPolynomial (Fin (finrank K (centralizer A))) K) :=
  fun i j => ∑ b, C ((centralizerBasis A b).val i j) * X b
def determinantPolynomial (A : SquareMatrix ι K) :
    MvPolynomial (Fin (finrank K (centralizer A))) K :=
  (coordinateMatrix A).det
theorem eval_coordinateMatrix (A : SquareMatrix ι K) (B : centralizer A) :
    (coordinateMatrix A).map (eval (fun b => (centralizerBasis A).repr B b)) = B.val := by
  classical
  ext i j
  have h := congrArg (fun W : centralizer A => W.val i j)
    ((centralizerBasis A).sum_repr B)
  simp only [coordinateMatrix, Matrix.map_apply, map_sum, map_mul, eval_C, eval_X]
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm] using h
theorem eval_determinantPolynomial (A : SquareMatrix ι K) (B : centralizer A) :
    eval (fun b => (centralizerBasis A).repr B b) (determinantPolynomial A) =
      B.val.det := by
  rw [determinantPolynomial, RingHom.map_det]
  change ((coordinateMatrix A).map (eval (fun b => (centralizerBasis A).repr B b))).det = _
  rw [eval_coordinateMatrix]
theorem determinantPolynomial_ne_zero (A : SquareMatrix ι K) :
    determinantPolynomial A ≠ 0 := by
  intro h
  have he := eval_determinantPolynomial A (centralizerOne A)
  simp [h, centralizerOne] at he
end CentralizerDimension
namespace MatrixFieldExtension
open Matrix
variable {K L ι : Type*} [Field K] [Field L] [Fintype ι] [DecidableEq ι]
theorem rank_map (φ : K →+* L) (M : SquareMatrix ι K) :
    (M.map φ).rank = M.rank := by
  classical
  obtain ⟨U, V, d, h⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal M
  let P := (U.map Matrix.TransvectionStruct.toMatrix).prod
  let Q := (V.map Matrix.TransvectionStruct.toMatrix).prod
  have hP : P.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod U
  have hQ : Q.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod V
  have hP' : (P.map φ).det = 1 := by
    change (φ.mapMatrix P).det = 1
    rw [← φ.map_det, hP, map_one]
  have hQ' : (Q.map φ).det = 1 := by
    change (φ.mapMatrix Q).det = 1
    rw [← φ.map_det, hQ, map_one]
  have h' : P.map φ * M.map φ * Q.map φ = diagonal (φ ∘ d) := by
    simpa only [Matrix.map_mul, Matrix.diagonal_map (map_zero φ), Function.comp_def] using
      congrArg (fun X : SquareMatrix ι K => X.map φ) h
  calc
    (M.map φ).rank = (P.map φ * M.map φ * Q.map φ).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hQ' ▸ isUnit_one),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hP' ▸ isUnit_one)]
    _ = (diagonal (φ ∘ d)).rank := congrArg Matrix.rank h'
    _ = (diagonal d).rank := by
      simp only [Matrix.rank_diagonal, Function.comp_apply, map_ne_zero]
    _ = (P * M * Q).rank := congrArg Matrix.rank h.symm
    _ = M.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hQ ▸ isUnit_one),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hP ▸ isUnit_one)]
theorem finrank_ker_map (φ : K →+* L) (M : SquareMatrix ι K) :
    finrank L (ker (M.map φ).mulVecLin) =
      finrank K (ker M.mulVecLin) := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  have h' := (M.map φ).mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at h
  change (M.map φ).rank + _ = _ at h'
  rw [rank_map] at h'
  simp only [finrank_fintype_fun_eq_card] at h h'
  omega
variable [Algebra K L]
end MatrixFieldExtension
namespace CentralizerBaseChange
open Matrix CentralizerDimension MatrixFieldExtension
variable {K L ι : Type*} [Field K] [Field L]
  [Fintype ι] [DecidableEq ι]
def equationMatrix (A : SquareMatrix ι K) : Matrix (ι × ι) (ι × ι) K :=
  fun i j => (if i.2 = j.2 then A i.1 j.1 else 0) -
    (if i.1 = j.1 then A j.2 i.2 else 0)
theorem equationMatrix_mulVec (A B : SquareMatrix ι K) :
    equationMatrix A *ᵥ uncurry B = uncurry (A * B - B * A) := by
  funext ij
  rcases ij with ⟨i,j⟩
  change (∑ a : ι × ι, ((if j = a.2 then A i a.1 else 0) -
    (if i = a.1 then A a.2 j else 0)) * B a.1 a.2) =
    (∑ a, A i a * B a j) - ∑ a, B i a * A a j
  simp only [sum_prod_type, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true, mul_comm]
omit [Fintype ι] in
@[simp] theorem equationMatrix_map (A : SquareMatrix ι K) (φ : K →+* L) :
    equationMatrix (A.map φ) = (equationMatrix A).map φ := by
  ext i j
  simp only [equationMatrix, Matrix.map_apply, map_sub, apply_ite φ, map_zero]
def centralizerKernelEquiv (A : SquareMatrix ι K) :
    centralizer A ≃ₗ[K] ker (equationMatrix A).mulVecLin where
  toFun B := ⟨uncurry B.val, by
    change equationMatrix A *ᵥ uncurry B.val = 0
    rw [equationMatrix_mulVec, sub_eq_zero.mpr B.property]
    rfl⟩
  invFun v := ⟨(fun i j => v.val (i,j)), by
    apply sub_eq_zero.mp
    have h := equationMatrix_mulVec A (show SquareMatrix ι K from fun i j => v.val (i,j))
    ext i j
    exact (congrFun h (i,j)).symm.trans (congrFun v.property (i,j))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable [Algebra K L]
theorem finrank_centralizer_map (A : SquareMatrix ι K) :
    finrank L (centralizer (A.map (algebraMap K L))) =
      finrank K (centralizer A) := by
  calc
    _ = finrank L (ker (equationMatrix (A.map (algebraMap K L))).mulVecLin) :=
      (centralizerKernelEquiv _).finrank_eq
    _ = finrank L (ker ((equationMatrix A).map (algebraMap K L)).mulVecLin) := by
      rw [equationMatrix_map]
    _ = finrank K (ker (equationMatrix A).mulVecLin) :=
      finrank_ker_map _ _
    _ = _ := (centralizerKernelEquiv _).finrank_eq.symm
def flatten (F : Type*) [Field F] (ι : Type*) :
    SquareMatrix ι F ≃ₗ[F] (ι × ι → F) where
  toFun := uncurry
  invFun := curry
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def mapCentralizer (A : SquareMatrix ι K) (B : centralizer A) :
    centralizer (A.map (algebraMap K L)) :=
  ⟨B.val.map (algebraMap K L), by
    change A.map _ * B.val.map _ = B.val.map _ * A.map _
    rw [← Matrix.map_mul, ← Matrix.map_mul, B.property]⟩
theorem mapCentralizer_linearIndependent {κ : Type*}
    (A : SquareMatrix ι K) (b : Basis κ K (centralizer A)) :
    LinearIndependent L (fun i => mapCentralizer (L := L) A (b i)) := by
  have hb : LinearIndependent K (fun i => uncurry (b i).val) :=
    (b.linearIndependent.map' (centralizer A).subtype (Submodule.ker_subtype _)).map'
      (flatten K ι).toLinearMap (LinearEquiv.ker _)
  have hm : LinearIndependent L (fun i => algebraMap K L ∘ uncurry (b i).val) :=
    (linearIndependent_algebraMap_comp_iff (R := K) (S := L)).mpr hb
  exact hm.of_comp ((flatten L ι).toLinearMap.comp (centralizer (A.map (algebraMap K L))).subtype)
def centralizerBasisMap {κ : Type*} [Fintype κ]
    (A : SquareMatrix ι K) (b : Basis κ K (centralizer A)) :
    Basis κ L (centralizer (A.map (algebraMap K L))) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i => mapCentralizer (L := L) A (b i))
    (mapCentralizer_linearIndependent A b)
    (by rw [finrank_centralizer_map, finrank_eq_card_basis b])
@[simp] theorem centralizerBasisMap_apply {κ : Type*} [Fintype κ]
    (A : SquareMatrix ι K) (b : Basis κ K (centralizer A)) (i : κ) :
    centralizerBasisMap (L := L) A b i = mapCentralizer A (b i) := by
  simp only [centralizerBasisMap, coe_basisOfLinearIndependentOfCardEqFinrank']
end CentralizerBaseChange
namespace CoordinateGauge
open Module Submodule
variable {K ι : Type*} [Field K] [Fintype ι]
theorem exists_coordinate_gauge (S : Submodule K (ι → K)) :
    ∃ a : Fin (finrank K S) → ι, Injective a ∧
      Bijective (fun x : S => fun j => x.val (a j)) := by
  classical
  let q (i : ι) : Dual K S := (LinearMap.proj i).comp S.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K q
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let r : S →ₗ[K] (κ → K) := LinearMap.pi fun j => q (a j)
  have hri : Injective r := by
    apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hz : ∀ j, q (a j) x = 0 := congrFun (show r x = 0 from hx)
    have hs : ∀ g ∈ Submodule.span K (range (q ∘ a)), g x = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem z hz' => obtain ⟨j, rfl⟩ := hz'; exact hz j
      | zero => rfl
      | add y z _ _ hy hz => simp only [LinearMap.add_apply, hy, hz, add_zero]
      | smul c y _ hy => simp only [LinearMap.smul_apply, hy, smul_zero]
    have hcoord (i : ι) : q i x = 0 := by
      apply hs
      rw [hspan]
      exact Submodule.subset_span (mem_range_self i)
    change x = 0
    apply Subtype.ext
    funext i
    exact hcoord i
  have hc : card κ = finrank K S := by
    apply Nat.le_antisymm
    · simpa only [Subspace.dual_finrank_eq] using hli.fintype_card_le_finrank
    · simpa only [finrank_fintype_fun_eq_card] using
        (LinearMap.finrank_le_finrank_of_injective hri)
  have hrs : Surjective r :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa only [finrank_fintype_fun_eq_card] using hc.symm)).mp hri
  let e := equivFinOfCardEq hc
  refine ⟨a ∘ e.symm, ha.comp e.symm.injective, ?_, ?_⟩
  · intro x y h
    apply hri
    funext j
    have he := congrFun h (e j)
    change x.val (a j) = y.val (a j)
    simpa only [Function.comp_apply, e.symm_apply_apply] using he
  · intro v
    obtain ⟨x, hx⟩ := hrs (v ∘ e)
    refine ⟨x, ?_⟩
    funext j
    have he := congrFun hx (e.symm j)
    simpa only [r, LinearMap.pi_apply, q, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply, Function.comp_apply, e.apply_symm_apply] using he
end CoordinateGauge
end

section
namespace CoordinateNormalization
open Matrix MvPolynomial CoordinateGauge
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Infinite K]
  [Fintype ι] [DecidableEq ι]
theorem exists_base_eval_ne_zero {κ : Type*} (p : MvPolynomial κ L) (hp : p ≠ 0) :
    ∃ x : κ → K, MvPolynomial.eval (algebraMap K L ∘ x) p ≠ 0 := by
  classical
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun _ => range (algebraMap K L))
    (fun _ => Set.infinite_range_of_injective (algebraMap K L).injective)
  intro x hx
  choose y hy using fun i => hx i (Set.mem_univ i)
  have he : algebraMap K L ∘ y = x := funext hy
  simp only [← he, h, map_zero]
def basisDeterminant {κ : Type*} [Fintype κ]
    (S : Submodule L ((ι × ι) → L)) (b : Basis κ L S) : MvPolynomial κ L :=
  Matrix.det (of fun i j => ∑ a, C ((b a).val (i,j)) * X a)
theorem eval_basisDeterminant {κ : Type*} [Fintype κ]
    (S : Submodule L ((ι × ι) → L)) (b : Basis κ L S) (v : S) :
    MvPolynomial.eval (fun a => b.repr v a) (basisDeterminant S b) =
      Matrix.det (curry v.val) := by
  classical
  unfold basisDeterminant
  rw [RingHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.eval (fun a => b.repr v a)
    (∑ a, C ((b a).val (i,j)) * X a) = v.val (i,j)
  simp only [map_sum, map_mul, eval_C, eval_X]
  have h := congrArg (fun z : S => z.val (i,j)) (b.sum_repr v)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm] using h
theorem exists_invertible_coordinate_gauge
    (S : Submodule L ((ι × ι) → L))
    (hS : ∃ v : S, Matrix.det (curry v.val) ≠ 0) :
    ∃ (a : Fin (finrank L S) → ι × ι) (v : S),
      Injective a ∧ Matrix.det (curry v.val) ≠ 0 ∧
      ∀ j, ∃ c : K, v.val (a j) = algebraMap K L c := by
  classical
  obtain ⟨a, hai, hab⟩ := exists_coordinate_gauge S
  let r : S →ₗ[L] (Fin (finrank L S) → L) :=
    LinearMap.pi fun j => (LinearMap.proj (a j)).comp S.subtype
  let e : S ≃ₗ[L] (Fin (finrank L S) → L) := LinearEquiv.ofBijective r hab
  let b := Basis.ofEquivFun e
  have hp : basisDeterminant S b ≠ 0 := by
    obtain ⟨v, hv⟩ := hS
    intro h
    apply hv
    rw [← eval_basisDeterminant S b v, h, map_zero]
  obtain ⟨x, hx⟩ := exists_base_eval_ne_zero (K := K) (basisDeterminant S b) hp
  let v := e.symm (algebraMap K L ∘ x)
  have hre : (fun j => b.repr v j) = algebraMap K L ∘ x := by
    funext j
    simp only [b, Basis.ofEquivFun_repr_apply, v, LinearEquiv.apply_symm_apply]
  refine ⟨a, v, hai, ?_, ?_⟩
  · rwa [← hre, eval_basisDeterminant] at hx
  · intro j
    refine ⟨x j, ?_⟩
    have h := congrFun (e.apply_symm_apply (algebraMap K L ∘ x)) j
    exact h
end CoordinateNormalization
namespace OrbitNormalization
open Matrix CentralizerDimension CentralizerBaseChange CoordinateNormalization
variable {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]
def intertwinerSpace (A C : SquareMatrix ι L) : Submodule L (ι × ι → L) :=
  { carrier := {v | A * Matrix.of (curry v) = Matrix.of (curry v) * C}
    zero_mem' := by change A * 0 = 0 * C; simp, add_mem' := by
      intro v w hv hw
      change A * (Matrix.of (curry v) + Matrix.of (curry w)) =
        (Matrix.of (curry v) + Matrix.of (curry w)) * C
      rw [mul_add, add_mul, hv, hw]
    smul_mem' := by
      intro c v hv
      change A * (c • Matrix.of (curry v)) =
        (c • Matrix.of (curry v)) * C
      rw [Matrix.mul_smul, hv, Matrix.smul_mul] }
def intertwinerEquivCentralizer (A C : SquareMatrix ι L)
    (P : (SquareMatrix ι L)ˣ) (hP : A * (P : SquareMatrix ι L) = (P : SquareMatrix ι L) * C) :
    centralizer C ≃ₗ[L] intertwinerSpace A C := by
  have hCP : C * (↑P⁻¹ : SquareMatrix ι L) = (↑P⁻¹ : SquareMatrix ι L) * A := by
    have h := congrArg (fun M : SquareMatrix ι L => (↑P⁻¹ : SquareMatrix ι L) * M * (↑P⁻¹ : SquareMatrix ι L)) hP
    simp only [← mul_assoc, Units.inv_mul, one_mul] at h
    simpa only [mul_assoc, Units.mul_inv, mul_one] using h.symm
  refine
    { toFun := fun B => ⟨uncurry ((P : SquareMatrix ι L) * B.val), by
        change A * ((P : SquareMatrix ι L) * B.val) = ((P : SquareMatrix ι L) * B.val) * C
        rw [← mul_assoc, hP, mul_assoc, B.property, ← mul_assoc]⟩
      invFun := fun v => ⟨(↑P⁻¹ : SquareMatrix ι L) * Matrix.of (curry v.val), by
        change C * ((↑P⁻¹ : SquareMatrix ι L) * Matrix.of (curry v.val)) =
          ((↑P⁻¹ : SquareMatrix ι L) * Matrix.of (curry v.val)) * C
        rw [← mul_assoc, hCP, mul_assoc, v.property, ← mul_assoc]⟩
      left_inv := fun B => by
        apply Subtype.ext
        change (↑P⁻¹ : SquareMatrix ι L) * ((P : SquareMatrix ι L) * B.val) = B.val
        rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun v => by
        apply Subtype.ext
        change uncurry ((P : SquareMatrix ι L) *
          ((↑P⁻¹ : SquareMatrix ι L) * Matrix.of (curry v.val))) = v.val
        rw [← mul_assoc, Units.mul_inv, one_mul]
        rfl
      map_add' := fun B D => by
        apply Subtype.ext
        change uncurry ((P : SquareMatrix ι L) * (B.val + D.val)) = _
        rw [mul_add]
        rfl
      map_smul' := fun c B => by
        apply Subtype.ext
        change uncurry ((P : SquareMatrix ι L) * (c • B.val)) = _
        rw [Matrix.mul_smul]
        rfl }
variable {K : Type*} [Field K] [Algebra K L] [Infinite K]
theorem exists_normalized_intertwiner (A : SquareMatrix ι L) (C : SquareMatrix ι K)
    (P : (SquareMatrix ι L)ˣ)
    (hP : A * (P : SquareMatrix ι L) = (P : SquareMatrix ι L) * C.map (algebraMap K L)) :
    ∃ (a : Fin (finrank K (centralizer C)) → ι × ι)
      (Q : (SquareMatrix ι L)ˣ),
      Injective a ∧
      A * (Q : SquareMatrix ι L) = (Q : SquareMatrix ι L) * C.map (algebraMap K L) ∧
      ∀ j, ∃ c : K, (Q : SquareMatrix ι L) (a j).1 (a j).2 = algebraMap K L c := by
  classical
  let S := intertwinerSpace A (C.map (algebraMap K L))
  have hd : finrank L S = finrank K (centralizer C) :=
    (intertwinerEquivCentralizer A _ P hP).finrank_eq.symm.trans
      (finrank_centralizer_map C)
  have hS : ∃ v : S, Matrix.det (curry v.val) ≠ 0 := by
    refine ⟨⟨uncurry (P : SquareMatrix ι L), hP⟩, ?_⟩
    exact (Matrix.isUnits_det_units P).ne_zero
  obtain ⟨a, v, hai, hv, hvK⟩ := exists_invertible_coordinate_gauge (K := K) S hS
  obtain ⟨Q, hQ⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hv)
  let e := finCongr hd
  refine ⟨a ∘ e.symm, Q, hai.comp e.symm.injective, ?_, ?_⟩
  · rw [hQ]
    exact v.property
  · intro j
    obtain ⟨c, hc⟩ := hvK (e.symm j)
    exact ⟨c, by simpa only [hQ, Function.comp_apply, curry] using hc⟩
end OrbitNormalization
namespace CentralizerParameters
open Matrix MvPolynomial CentralizerDimension CentralizerBaseChange
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
def coefficients (C : SquareMatrix ι K)
    (B : centralizer (C.map (algebraMap K L))) :
    Fin (finrank K (centralizer C)) → L :=
  (centralizerBasisMap C (centralizerBasis C)).repr B
theorem entry_expansion (C : SquareMatrix ι K)
    (B : centralizer (C.map (algebraMap K L))) (i j : ι) :
    B.val i j = ∑ a, coefficients C B a * algebraMap K L ((centralizerBasis C a).val i j) := by
  have h := congrArg (fun D : centralizer (C.map (algebraMap K L)) => D.val i j)
    ((centralizerBasisMap C (centralizerBasis C)).sum_repr B)
  simpa only [coefficients, Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, centralizerBasisMap_apply,
    mapCentralizer, Matrix.map_apply] using h.symm
theorem eval_determinant (C : SquareMatrix ι K)
    (B : centralizer (C.map (algebraMap K L))) :
    MvPolynomial.aeval (coefficients C B) (determinantPolynomial C) = B.val.det := by
  rw [determinantPolynomial, AlgHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.aeval (coefficients C B)
    (∑ a, MvPolynomial.C ((centralizerBasis C a).val i j) * X a) = B.val i j
  simp only [map_sum, map_mul, aeval_C, aeval_X]
  rw [entry_expansion C B i j]
  apply sum_congr rfl
  intro a _
  exact mul_comm _ _
theorem determinant_relation (C : SquareMatrix ι K)
    (B : centralizer (C.map (algebraMap K L))) (hB : B.val.det = 0) :
    determinantPolynomial C ≠ 0 ∧
      MvPolynomial.aeval (coefficients C B) (determinantPolynomial C) = 0 :=
  ⟨determinantPolynomial_ne_zero C, (eval_determinant C B).trans hB⟩
end CentralizerParameters
namespace MatrixSubfield
open Matrix
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem mul_mem (F : IntermediateField K L) (A B : SquareMatrix ι L)
    (hA : ∀ i j, A i j ∈ F) (hB : ∀ i j, B i j ∈ F) :
    ∀ i j, (A * B) i j ∈ F := by
  intro i j
  exact F.sum_mem fun k _ => F.mul_mem (hA i k) (hB k j)
theorem unit_inv_mem (F : IntermediateField K L) (P : (SquareMatrix ι L)ˣ)
    (hP : ∀ i j, (P : SquareMatrix ι L) i j ∈ F) :
    ∀ i j, (↑P⁻¹ : SquareMatrix ι L) i j ∈ F := by
  let A : SquareMatrix ι F := fun i j => ⟨(P : SquareMatrix ι L) i j, hP i j⟩
  have hA : A.map (algebraMap F L) = (P : SquareMatrix ι L) := rfl
  have hd : A.det ≠ 0 := by
    intro h
    have he : algebraMap F L A.det = (P : SquareMatrix ι L).det :=
      (algebraMap F L).map_det A
    rw [h, map_zero] at he
    exact (Matrix.isUnits_det_units P).ne_zero he.symm
  have hi := congrArg (fun M : SquareMatrix ι F => M.map (algebraMap F L))
    (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hd))
  simp only [Matrix.map_mul, hA, Matrix.map_one _ (map_zero _) (map_one _)] at hi
  have he : A⁻¹.map (algebraMap F L) = (↑P⁻¹ : SquareMatrix ι L) := by
    calc
      _ = (A⁻¹.map (algebraMap F L) * (P : SquareMatrix ι L)) * (↑P⁻¹ : SquareMatrix ι L) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hi, one_mul]
  intro i j
  rw [← he]
  exact ((A⁻¹) i j).property
end MatrixSubfield
namespace ParameterBounds
open Algebra MvPolynomial
universe u
variable {K A : Type u} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem field_adjoin_trdeg_lt_of_relation_fintype {L : Type u} [Field L] [Algebra K L]
    {κ : Type*} [Fintype κ] (x : κ → L) (p : MvPolynomial κ K) (hp : p ≠ 0)
    (hx : aeval x p = 0) :
    trdeg K (IntermediateField.adjoin K (range x)) < (card κ : Cardinal) := by
  classical
  let e := Fintype.equivFin κ
  let y := x ∘ e.symm
  have hy : range y = range x := e.symm.surjective.range_comp x
  rw [← hy]
  apply field_adjoin_trdeg_lt_of_relation y (MvPolynomial.rename e p)
  · exact fun h => hp ((MvPolynomial.rename_injective e e.injective) (by simpa using h))
  · simpa only [MvPolynomial.aeval_rename, y, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id] using hx
end ParameterBounds
namespace CommutingPairs
open Matrix CentralizerDimension CentralizerParameters OrbitNormalization
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
theorem normalized_pair_field_bound {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) L) (C : Matrix (Fin n) (Fin n) K)
    (P : (Matrix (Fin n) (Fin n) L)ˣ)
    (hP : A * (P : Matrix (Fin n) (Fin n) L) =
      (P : Matrix (Fin n) (Fin n) L) * C.map (algebraMap K L))
    (hAB : A * B = B * A) (hB : B.det = 0) :
    ∃ F : IntermediateField K L,
      trdeg K F < (n * n : ℕ) ∧
      (∀ i j, A i j ∈ F) ∧ (∀ i j, B i j ∈ F) := by
  classical
  obtain ⟨a, Q, hai, hQ, hQa⟩ := exists_normalized_intertwiner A C P hP
  let j := finrank K (centralizer C)
  let C' := C.map (algebraMap K L)
  have hC' : C' = (↑Q⁻¹ : Matrix (Fin n) (Fin n) L) * A * (Q : Matrix (Fin n) (Fin n) L) := by
    calc
      _ = (↑Q⁻¹ : Matrix (Fin n) (Fin n) L) * ((Q : Matrix (Fin n) (Fin n) L) * C') := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [← hQ, mul_assoc]
  let B' : centralizer C' := ⟨(↑Q⁻¹ : Matrix (Fin n) (Fin n) L) * B * (Q : Matrix (Fin n) (Fin n) L), by
    change C' * _ = _ * C'
    rw [hC']
    simp only [mul_assoc]
    simp only [← mul_assoc (Q : Matrix (Fin n) (Fin n) L), Units.mul_inv, one_mul]
    simp only [← mul_assoc]
    rw [mul_assoc (↑Q⁻¹ : Matrix (Fin n) (Fin n) L) A B, hAB, ← mul_assoc]⟩
  let κ := {p : Fin n × Fin n // p ∉ range a} ⊕ Fin j
  let x : κ → L := Sum.elim
    (fun p => (Q : Matrix (Fin n) (Fin n) L) p.val.1 p.val.2)
    (coefficients C B')
  let F := IntermediateField.adjoin K (range x)
  have hx (i : κ) : x i ∈ F := IntermediateField.subset_adjoin K _ (mem_range_self i)
  have ha_card : card {p : Fin n × Fin n // p ∈ range a} = j := by
    simpa only [card_fin] using (card_congr (Equiv.ofInjective a hai)).symm
  have hj : j ≤ n * n := by
    simpa only [card_fin, card_prod] using Fintype.card_le_of_injective a hai
  have hκ : card κ = n * n := by
    simp only [κ, card_sum, card_subtype_compl, ha_card,
      card_prod, card_fin]
    exact Nat.sub_add_cancel hj
  have hB' : B'.val.det = 0 := (Matrix.det_units_conj' Q B).trans hB
  obtain ⟨hp, hxp⟩ := determinant_relation C B' hB'
  have hFp : trdeg K F < (card κ : Cardinal) := by
    apply ParameterBounds.field_adjoin_trdeg_lt_of_relation_fintype x
      (MvPolynomial.rename (Sum.inr : Fin j → κ) (determinantPolynomial C))
    · exact fun h => hp ((MvPolynomial.rename_injective _ Sum.inr_injective) (by simpa using h))
    · simpa only [MvPolynomial.aeval_rename, Function.comp_def, x, Sum.elim_inr] using hxp
  have hQF : ∀ i j, (Q : Matrix (Fin n) (Fin n) L) i j ∈ F := by
    intro i j
    by_cases h : (i,j) ∈ range a
    · obtain ⟨b, hb⟩ := h
      obtain ⟨c, hc⟩ := hQa b
      rw [hb] at hc
      rw [hc]
      exact F.algebraMap_mem c
    · exact hx (Sum.inl ⟨(i,j), h⟩)
  have hQiF := MatrixSubfield.unit_inv_mem F Q hQF
  have hCF : ∀ i j, C' i j ∈ F := fun i j => F.algebraMap_mem (C i j)
  have hBF : ∀ i j, B'.val i j ∈ F := by
    intro i j
    rw [entry_expansion C B' i j]
    exact F.sum_mem fun b _ => F.mul_mem (hx (Sum.inr b)) (F.algebraMap_mem _)
  have hAeq : A = (Q : Matrix (Fin n) (Fin n) L) * C' * (↑Q⁻¹ : Matrix (Fin n) (Fin n) L) := by
    rw [← hQ, mul_assoc, Units.mul_inv, mul_one]
  have hBeq : B = (Q : Matrix (Fin n) (Fin n) L) * B'.val * (↑Q⁻¹ : Matrix (Fin n) (Fin n) L) := by
    change B = (Q : Matrix (Fin n) (Fin n) L) *
      ((↑Q⁻¹ : Matrix (Fin n) (Fin n) L) * B * (Q : Matrix (Fin n) (Fin n) L)) *
      (↑Q⁻¹ : Matrix (Fin n) (Fin n) L)
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨F, ?_, ?_, ?_⟩
  · simpa only [hκ] using hFp
  · rw [hAeq]
    exact MatrixSubfield.mul_mem F _ _ (MatrixSubfield.mul_mem F _ _ hQF hCF) hQiF
  · rw [hBeq]
    exact MatrixSubfield.mul_mem F _ _ (MatrixSubfield.mul_mem F _ _ hQF hBF) hQiF
end CommutingPairs
end

section
namespace NilpotentOrbits
open scoped DirectSum
open Submodule Module Polynomial Ideal Submodule.IsPrincipal Submodule.Quotient
section Decomposition
variable {R M : Type*} [CommRing R] [IsPrincipalIdealRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
theorem decomposition_of_generators {p : R} (hp : Irreducible p)
    (hM : Module.IsTorsion' M (Submonoid.powers p))
    (d : ℕ) (s : Fin d → M) (hs : Submodule.span R (range s) = ⊤) :
    ∃ k : Fin d → ℕ, Nonempty (M ≃ₗ[R] ⨁ i : Fin d, R ⧸ R ∙ p ^ k i) := by
  classical
  induction d generalizing M with
  | zero =>
    use finZeroElim
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    have : Unique M :=
      ⟨⟨0⟩, fun x => by dsimp; rw [← Submodule.mem_bot R, hs]; exact Submodule.mem_top⟩
    exact ⟨0⟩
  | succ d IH =>
    have : ∀ x : M, Decidable (x = 0) := fun _ => by classical infer_instance
    obtain ⟨j, hj⟩ := exists_isTorsionBy hM d.succ d.succ_ne_zero s hs
    let s' : Fin d → M ⧸ R ∙ s j := Submodule.Quotient.mk ∘ s ∘ j.succAbove

    have := IH ?_ s' ?_
    · obtain ⟨k, ⟨f⟩⟩ := this
      clear IH
      have : ∀ i : Fin d,
          ∃ x : M, p ^ k i • x = 0 ∧ f (Submodule.Quotient.mk x) = DirectSum.lof R _ _ i 1 := by
        intro i
        let fi := f.symm.toLinearMap.comp (DirectSum.lof _ _ _ i)
        obtain ⟨x, h0, h1⟩ := exists_smul_eq_zero_and_mk_eq hp hM hj fi; refine ⟨x, h0, ?_⟩; rw [h1]
        simp only [fi, LinearMap.coe_comp, f.symm.coe_toLinearMap, f.apply_symm_apply,
          Function.comp_apply]
      refine ⟨?_, ⟨?_⟩⟩
      · exact fun a => (fun i => (Option.rec (pOrder hM (s j)) k i : ℕ)) (finSuccEquiv d a)
      · refine
          (lequivProdOfRightSplitExact
            (g := f.toLinearMap.comp <| mkQ _)
            (f := (DirectSum.toModule _ _ _ fun i => (liftQSpanSingleton (p ^ k i)
                (toSpanSingleton _ _ _)
                (show (toSpanSingleton R M (this i).choose) (p ^ k i) = 0 from
                  (this i).choose_spec.left) : R ⧸ _ →ₗ[R] _)))
              (R ∙ s j).injective_subtype ?_ ?_).symm ≪≫ₗ
          (((quotTorsionOfEquivSpanSingleton R M (s j)).symm ≪≫ₗ
            (quotEquivOfEq (torsionOf R M (s j)) _
              (Ideal.torsionOf_eq_span_pow_pOrder hp hM (s j)))).prodCongr (.refl _ _)) ≪≫ₗ
          (@DirectSum.lequivProdDirectSum R _ _
            (fun i => R ⧸ R ∙ p ^ @Option.rec _ (fun _ => ℕ) (pOrder hM <| s j) k i) _ _).symm ≪≫ₗ
          (DirectSum.lequivCongrLeft R (finSuccEquiv d).symm)
        · rw [range_subtype, LinearEquiv.ker_comp, ker_mkQ]
        · rw [LinearMap.comp_assoc]
          ext i : 3
          simp only [LinearMap.coe_comp, Function.comp_apply, mkQ_apply]
          rw [LinearEquiv.coe_toLinearMap, LinearMap.id_apply, DirectSum.toModule_lof,
            liftQSpanSingleton_apply, LinearMap.toSpanSingleton_apply_one, Ideal.Quotient.mk_eq_mk,
            map_one (Ideal.Quotient.mk _), (this i).choose_spec.right]
    · exact (mk_surjective _).forall.mpr fun x =>
        ⟨(@hM x).choose, by rw [← Quotient.mk_smul, (@hM x).choose_spec, Quotient.mk_zero]⟩
    · have hs' := congr_arg (Submodule.map <| mkQ <| R ∙ s j) hs
      rw [Submodule.map_span, Submodule.map_top, range_mkQ] at hs'
      simp only [s']; rw [← Function.comp_assoc, range_comp (_ ∘ s), Fin.range_succAbove]
      rw [← range_comp, ← Set.insert_image_compl_eq_range _ j, Function.comp_apply,
        mkQ_apply, (Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _),
        Submodule.span_insert_zero] at hs'
      exact hs'
end Decomposition
section Nilpotent
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
abbrev Block (e : ℕ) := K[X] ⧸ span {(X : K[X]) ^ e}
theorem torsion_of_nilpotent (f : Module.End K V) (hf : IsNilpotent f) :
    Module.IsTorsion' (Module.AEval' f) (Submonoid.powers (X : K[X])) := by
  obtain ⟨e, he⟩ := hf
  intro x
  refine ⟨⟨X ^ e, ⟨e, rfl⟩⟩, ?_⟩
  change (X ^ e : K[X]) • x = 0
  obtain ⟨v, rfl⟩ := (Module.AEval'.of f).surjective x
  rw [Module.AEval'.X_pow_smul_of, he, zero_smul, map_zero]
theorem nilpotent_decomposition {n : ℕ} (b : Basis (Fin n) K V)
    (f : Module.End K V) (hf : IsNilpotent f) :
    ∃ e : Fin n → ℕ,
      Nonempty (Module.AEval' f ≃ₗ[K[X]] ⨁ i : Fin n, Block (K := K) (e i)) := by
  let b' := b.map (Module.AEval'.of f)
  exact decomposition_of_generators Polynomial.irreducible_X
    (torsion_of_nilpotent f hf) n b'
    (Submodule.span_eq_top_of_span_eq_top K K[X] _ b'.span_eq)
theorem unit_conjugacy_of_intertwiner (f g : Module.End K V)
    (L : V ≃ₗ[K] V) (hL : ∀ v, L (f v) = g (L v)) :
    ∃ U : (Module.End K V)ˣ, g = (U : Module.End K V) * f * (↑U⁻¹ : Module.End K V) := by
  let U := (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm L
  have hu : (U : Module.End K V) = L.toLinearMap := rfl
  have h : (U : Module.End K V) * f = g * (U : Module.End K V) := by
    ext v
    exact hL v
  refine ⟨U, ?_⟩
  rw [h, mul_assoc, Units.mul_inv, mul_one]
end Nilpotent
end NilpotentOrbits
namespace NilpotentBlocks
open Polynomial Module
open scoped DirectSum
variable {K : Type*} [Field K]
abbrev Block (e : ℕ) := K[X] ⧸ span {(X : K[X]) ^ e}
def blockBasis (e : ℕ) : Basis (Fin e) K (Block (K := K) e) :=
  (powerBasis' (monic_X_pow e)).basis.reindex (finCongr (natDegree_X_pow e))
@[simp] theorem blockBasis_apply (e : ℕ) (i : Fin e) :
    blockBasis (K := K) e i = Ideal.Quotient.mk _ ((X : K[X]) ^ i.val) := by
  change ((powerBasis' (monic_X_pow e)).basis.reindex
    (finCongr (natDegree_X_pow e))) i = AdjoinRoot.mk _ (X ^ i.val)
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
  simp only [AdjoinRoot.powerBasis'_gen]
  exact (map_pow (AdjoinRoot.mk _) X i.val).symm
theorem X_smul_blockBasis (e : ℕ) (i : Fin e) :
    (X : K[X]) • blockBasis (K := K) e i =
      if h : i.val + 1 < e then blockBasis e ⟨i.val + 1, h⟩ else 0 := by
  rw [blockBasis_apply]
  change Ideal.Quotient.mk _ ((X : K[X]) * X ^ i.val) = _
  rw [← pow_succ']
  split_ifs with h
  · exact (blockBasis_apply e ⟨i.val + 1, h⟩).symm
  · have he : i.val + 1 = e := by omega
    rw [he]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact subset_span (Set.mem_singleton _)
def sumBasis {n : ℕ} (e : Fin n → ℕ) :
    Basis (Σ i : Fin n, Fin (e i)) K (⨁ i : Fin n, Block (K := K) (e i)) :=
  DFinsupp.basis (fun i => blockBasis (e i))
@[simp] theorem sumBasis_apply {n : ℕ} (e : Fin n → ℕ)
    (i : Fin n) (j : Fin (e i)) :
    sumBasis (K := K) e ⟨i,j⟩ =
      DirectSum.lof K (Fin n) (fun i => Block (K := K) (e i)) i (blockBasis (e i) j) := by
  classical
  simp [sumBasis, DFinsupp.basis, Basis.coe_ofRepr]
  rfl
def action {n : ℕ} (e : Fin n → ℕ) :
    Module.End K (⨁ i : Fin n, Block (K := K) (e i)) where
  toFun x := (X : K[X]) • x
  map_add' := smul_add _
  map_smul' := by intro a x; exact smul_comm _ _ _
@[simp] theorem action_sumBasis {n : ℕ} (e : Fin n → ℕ)
    (i : Fin n) (j : Fin (e i)) :
    action (K := K) e (sumBasis e ⟨i,j⟩) =
      if h : j.val + 1 < e i then sumBasis e ⟨i,⟨j.val + 1,h⟩⟩ else 0 := by
  classical
  rw [sumBasis_apply]
  change (X : K[X]) • DirectSum.lof K (Fin n) (fun i => Block (K := K) (e i)) i (blockBasis (e i) j) = _
  have hmap := (DirectSum.lof K[X] (Fin n) (fun i => Block (K := K) (e i)) i).map_smul
    (X : K[X]) (blockBasis (e i) j)
  change DirectSum.lof K (Fin n) (fun i => Block (K := K) (e i)) i ((X : K[X]) • blockBasis (e i) j) =
    (X : K[X]) • DirectSum.lof K (Fin n) (fun i => Block (K := K) (e i)) i
      (blockBasis (e i) j) at hmap
  rw [← hmap, X_smul_blockBasis]
  split_ifs with h
  · exact (sumBasis_apply e i ⟨j.val + 1,h⟩).symm
  · exact map_zero _
def shiftMatrix {n : ℕ} (e : Fin n → ℕ) :
    Matrix (Σ i : Fin n, Fin (e i)) (Σ i : Fin n, Fin (e i)) K :=
  fun a b => if a.1 = b.1 ∧ a.2.val = b.2.val + 1 then 1 else 0
theorem toMatrix_action {n : ℕ} (e : Fin n → ℕ) :
    toMatrix (sumBasis (K := K) e) (sumBasis e) (action e) = shiftMatrix e := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [toMatrix_apply, action_sumBasis]
  split_ifs with h
  · simp only [Basis.repr_self, Finsupp.single_apply]
    by_cases hab : a = b
    · subst b
      simp [shiftMatrix, Fin.ext_iff, eq_comm]
    · have hba : b ≠ a := Ne.symm hab
      simp [shiftMatrix, hab, hba]
  · simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [shiftMatrix]
    split_ifs with hab
    · obtain ⟨rfl, hij⟩ := hab
      omega
    · rfl
end NilpotentBlocks
namespace NilpotentBlocks
open Polynomial Module
open scoped DirectSum
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem toMatrix_of_intertwiner {W ι : Type*} [AddCommGroup W] [Module K W]
    [Fintype ι] [DecidableEq ι] (b : Basis ι K W) (f : Module.End K V)
    (g : Module.End K W) (L : V ≃ₗ[K] W) (hL : ∀ v, L (f v) = g (L v)) :
    toMatrix (b.map L.symm) (b.map L.symm) f = toMatrix b b g := by
  rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
  congr 1
  apply LinearMap.ext
  intro x
  change L (f (L.symm x)) = g x
  rw [hL, L.apply_symm_apply]
theorem shift_basis_of_equiv {n : ℕ} (e : Fin n → ℕ) (f : Module.End K V)
    (L : V ≃ₗ[K] ⨁ i : Fin n, Block (K := K) (e i))
    (hL : ∀ v, L (f v) = action e (L v)) :
    ∃ b : Basis (Σ i : Fin n, Fin (e i)) K V,
      toMatrix b b f = shiftMatrix e := by
  classical
  refine ⟨(sumBasis e).map L.symm, ?_⟩
  have ht := toMatrix_of_intertwiner (K := K) (V := V)
    (W := ⨁ i : Fin n, Block (K := K) (e i)) (ι := Σ i : Fin n, Fin (e i))
    (sumBasis (K := K) e) f (action (K := K) e) L hL
  exact ht.trans (toMatrix_action (K := K) e)
theorem exists_shift_basis {n : ℕ} (b₀ : Basis (Fin n) K V)
    (f : Module.End K V) (hf : IsNilpotent f) :
    ∃ e : Fin n → ℕ, (∑ i, e i) = n ∧
      ∃ b : Basis (Σ i : Fin n, Fin (e i)) K V,
        toMatrix b b f = shiftMatrix e := by
  classical
  obtain ⟨e, ⟨E⟩⟩ := NilpotentOrbits.nilpotent_decomposition b₀ f hf
  let L : V ≃ₗ[K] ⨁ i : Fin n, Block (K := K) (e i) :=
    (Module.AEval'.of f).trans (E.restrictScalars K)
  have hL (v : V) : L (f v) = action e (L v) := by
    change E (Module.AEval'.of f (f v)) = (X : K[X]) • E (Module.AEval'.of f v)
    rw [← Module.AEval'.X_smul_of, E.map_smul]
  obtain ⟨b, hb⟩ := shift_basis_of_equiv e f L hL
  refine ⟨e, ?_, b, hb⟩
  have hc := (finrank_eq_card_basis b).symm.trans
    (finrank_eq_card_basis b₀)
  simpa only [Fintype.card_sigma, card_fin] using hc
end NilpotentBlocks
namespace NilpotentBlocks
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def indexEquiv {n : ℕ} (e : Fin n → ℕ) (he : (∑ i, e i) = n) :
    (Σ i : Fin n, Fin (e i)) ≃ Fin n :=
  equivFinOfCardEq (by simpa only [Fintype.card_sigma, card_fin] using he)
def shapeMatrix {n : ℕ} (e : Fin n → ℕ) (he : (∑ i, e i) = n) :
    Matrix (Fin n) (Fin n) K :=
  (shiftMatrix (K := K) e).reindex (indexEquiv e he) (indexEquiv e he)
@[simp] theorem shapeMatrix_map {L : Type*} [Field L] (φ : K →+* L)
    {n : ℕ} (e : Fin n → ℕ) (he : (∑ i, e i) = n) :
    (shapeMatrix (K := K) e he).map φ = shapeMatrix (K := L) e he := by
  ext i j
  simp [shapeMatrix, Matrix.reindex_apply, shiftMatrix]
theorem exists_shape_basis {n : ℕ} (b₀ : Basis (Fin n) K V)
    (f : Module.End K V) (hf : IsNilpotent f) :
    ∃ e : Fin n → ℕ, ∃ he : (∑ i, e i) = n,
      ∃ b : Basis (Fin n) K V, toMatrix b b f = shapeMatrix e he := by
  classical
  obtain ⟨e, he, b, hb⟩ := exists_shift_basis b₀ f hf
  refine ⟨e, he, b.reindex (indexEquiv e he), ?_⟩
  ext i j
  simpa only [toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
    shapeMatrix, Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrArg (fun M => M ((indexEquiv e he).symm i) ((indexEquiv e he).symm j)) hb
theorem matrix_conjugacy_of_basis {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (b : Basis (Fin n) K (Fin n → K)) :
    ∃ U : (Matrix (Fin n) (Fin n) K)ˣ,
      toMatrix b b (Matrix.toLinAlgEquiv' A) =
        (U : Matrix (Fin n) (Fin n) K) * A * (↑U⁻¹ : Matrix (Fin n) (Fin n) K) := by
  classical
  let E : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  let B := toMatrix b b (E A)
  have hL (v : Fin n → K) : b.equivFun (E A v) = E B (b.equivFun v) := by
    change b.repr (E A v) = B.mulVec (b.repr v)
    exact (LinearMap.toMatrix_mulVec_repr b b (E A) v).symm
  obtain ⟨U, hU⟩ := NilpotentOrbits.unit_conjugacy_of_intertwiner (E A) (E B) b.equivFun hL
  let W := Units.map E.symm.toRingHom.toMonoidHom U
  refine ⟨W, ?_⟩
  change B = E.symm (U : Module.End K (Fin n → K)) * A *
    E.symm (↑U⁻¹ : Module.End K (Fin n → K))
  have h := congrArg E.symm hU
  simpa only [map_mul, E.symm_apply_apply] using h
theorem canonical_nilpotent_form (K : Type*) [Field K] {L : Type*} [Field L]
    (φ : K →+* L) {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (hA : IsNilpotent A) :
    ∃ e : Fin n → ℕ, ∃ he : (∑ i, e i) = n,
      ∃ U : (Matrix (Fin n) (Fin n) L)ˣ,
        (shapeMatrix (K := K) e he).map φ =
          (U : Matrix (Fin n) (Fin n) L) * A * (↑U⁻¹ : Matrix (Fin n) (Fin n) L) := by
  obtain ⟨e, he, b, hb⟩ := exists_shape_basis (Pi.basisFun L (Fin n))
    (Matrix.toLinAlgEquiv' A) (hA.map Matrix.toLinAlgEquiv')
  obtain ⟨U, hU⟩ := matrix_conjugacy_of_basis A b
  exact ⟨e, he, U, by rw [shapeMatrix_map, ← hb]; exact hU⟩
end NilpotentBlocks
end

section
namespace CommutingPairs
open Matrix CentralizerDimension CentralizerParameters OrbitNormalization
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
theorem nilpotent_pair_field_bound {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) L) (hA : IsNilpotent A) (hB : IsNilpotent B)
    (hAB : A * B = B * A) :
    ∃ F : IntermediateField K L,
      trdeg K F ≤ (n * n - 1 : ℕ) ∧
      (∀ i j, A i j ∈ F) ∧ (∀ i j, B i j ∈ F) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hBd : B.det = 0 := by
    obtain ⟨r, hr⟩ := hB
    have hd : B.det ^ r = 0 := by rw [← Matrix.det_pow, hr, Matrix.det_zero]
    by_contra h
    exact pow_ne_zero r h hd
  obtain ⟨e, he, U, hU⟩ := NilpotentBlocks.canonical_nilpotent_form K (algebraMap K L) A hA
  have hP : A * (↑U⁻¹ : Matrix (Fin n) (Fin n) L) =
      (↑U⁻¹ : Matrix (Fin n) (Fin n) L) *
        (NilpotentBlocks.shapeMatrix (K := K) e he).map (algebraMap K L) := by
    rw [hU, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨F, hF, hAF, hBF⟩ := normalized_pair_field_bound A B
    (NilpotentBlocks.shapeMatrix e he) U⁻¹ hP hAB hBd
  refine ⟨F, ?_, hAF, hBF⟩
  have hpos : 0 < n * n := Nat.mul_pos hn hn
  have hc : n * n = (n * n - 1) + 1 := by omega
  rw [hc, Nat.cast_add, Nat.cast_one] at hF
  exact Cardinal.lt_natCast_add_one_iff.mp hF
end CommutingPairs
namespace FieldParameters
open Algebra MvPolynomial
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
theorem adjoin_trdeg_le {n : ℕ} (x : Fin n → L) :
    trdeg K (Algebra.adjoin K (range x)) ≤ (n : Cardinal) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  have h := trdeg_le_of_surjective (MvPolynomial.aeval (R := K) x).rangeRestrict
    (AlgHom.rangeRestrict_surjective (MvPolynomial.aeval (R := K) x))
  simpa only [trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] using h
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem field_adjoin_trdeg_le {n : ℕ} (x : Fin n → L) :
    trdeg K (IntermediateField.adjoin K (range x)) ≤ (n : Cardinal) := by
  rw [← trdeg_add_eq K (Algebra.adjoin K (range x)),
    trdeg_eq_zero (R := Algebra.adjoin K (range x)), add_zero]
  exact adjoin_trdeg_le x
theorem extend_field {p n : ℕ} (F : IntermediateField K L)
    (hF : trdeg K F ≤ (p : Cardinal)) (x : Fin n → L) :
    ∃ E : IntermediateField K L,
      F ≤ E ∧ trdeg K E ≤ (p + n : ℕ) ∧ (∀ i, x i ∈ E) := by
  let T := IntermediateField.adjoin F (range x)
  let E := T.restrictScalars K
  have : FaithfulSMul F T := (faithfulSMul_iff_algebraMap_injective F T).mpr
    (algebraMap F T).injective
  have : FaithfulSMul K F := (faithfulSMul_iff_algebraMap_injective K F).mpr
    (algebraMap K F).injective
  have hFE : F ≤ E := by
    intro y hy
    exact T.algebraMap_mem ⟨y, hy⟩
  have hx : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin F _ (mem_range_self i)
  refine ⟨E, hFE, ?_, hx⟩
  calc
    trdeg K E = trdeg K F + trdeg F T := (trdeg_add_eq K F (A := T)).symm
    _ ≤ (p : Cardinal) + n := add_le_add hF (field_adjoin_trdeg_le (K := F) x)
    _ = (p + n : ℕ) := by simp only [Nat.cast_add]
end FieldParameters
namespace GenericMatrix
open Matrix MvPolynomial
universe u
variable (L : Type u) [Field L] (n : ℕ)
abbrev CoordinateRing := MvPolynomial (Fin n × Fin n) L
abbrev FunctionField := FractionRing (CoordinateRing L n)
def coordinateMatrix : Matrix (Fin n) (Fin n) (CoordinateRing L n) :=
  fun i j => X (i,j)
def genericMatrix : Matrix (Fin n) (Fin n) (FunctionField L n) :=
  (coordinateMatrix L n).map (algebraMap (CoordinateRing L n) (FunctionField L n))
theorem coordinate_det_ne_zero : (coordinateMatrix L n).det ≠ 0 := by
  intro h
  let f : CoordinateRing L n →ₐ[L] L := aeval (fun ij => (1 : Matrix (Fin n) (Fin n) L) ij.1 ij.2)
  have he : (coordinateMatrix L n).map f = (1 : Matrix (Fin n) (Fin n) L) := by
    ext i j
    exact aeval_X _ _
  have hh := congrArg f h
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, he, Matrix.det_one, map_zero] at hh
  exact one_ne_zero hh
theorem generic_det_ne_zero : (genericMatrix L n).det ≠ 0 := by
  change ((algebraMap (CoordinateRing L n) (FunctionField L n)).mapMatrix
    (coordinateMatrix L n)).det ≠ 0
  rw [← RingHom.map_det]
  exact fun h => coordinate_det_ne_zero L n
    ((IsFractionRing.injective (CoordinateRing L n) (FunctionField L n)) (by simpa using h))
def genericUnit : (Matrix (Fin n) (Fin n) (FunctionField L n))ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (generic_det_ne_zero L n))).unit
@[simp] theorem genericUnit_val : (genericUnit L n : Matrix (Fin n) (Fin n) (FunctionField L n)) =
    genericMatrix L n := IsUnit.unit_spec _
theorem relative_trdeg : trdeg L (FunctionField L n) = (n * n : ℕ) := by
  have : IsAlgebraic (CoordinateRing L n) (FunctionField L n) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (CoordinateRing L n))
  have : FaithfulSMul (CoordinateRing L n) (FunctionField L n) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (IsFractionRing.injective (CoordinateRing L n) (FunctionField L n))
  rw [← trdeg_add_eq L (CoordinateRing L n), trdeg_eq_zero (R := CoordinateRing L n), add_zero]
  simp only [CoordinateRing, trdeg_of_isDomain, Cardinal.mk_prod,
    Cardinal.mk_fin, Cardinal.lift_mul, Cardinal.lift_natCast, Nat.cast_mul]
theorem field_eq_top_of_mem (K : Type u) [Field K] [Algebra K L]
    (E : IntermediateField K (FunctionField L n))
    (hc : ∀ x : L, algebraMap L (FunctionField L n) x ∈ E)
    (hx : ∀ i j, genericMatrix L n i j ∈ E) : E = ⊤ := by
  have hp : ∀ p : CoordinateRing L n,
      algebraMap (CoordinateRing L n) (FunctionField L n) p ∈ E := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C x =>
      change algebraMap (CoordinateRing L n) (FunctionField L n)
        (algebraMap L (CoordinateRing L n) x) ∈ E
      rw [← algebraMap_apply]
      exact hc x
    | add p q hp hq =>
      rw [map_add]
      exact E.add_mem hp hq
    | mul_X p ij hp =>
      rw [map_mul]
      exact E.mul_mem hp (hx ij.1 ij.2)
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨p, q, _, hz⟩ := IsFractionRing.div_surjective (CoordinateRing L n) z
  rw [← hz]
  exact E.div_mem (hp p) (hp q)
end GenericMatrix
namespace CyclicFrames
open Matrix
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
def MonomialBasis (r s : ι → ℕ) (A B : SquareMatrix ι L) (v : ι → L) : Prop :=
  ∀ i, (A ^ r i * B ^ s i).mulVec v = Pi.single i 1
theorem recover_frame (r s : ι → ℕ) (A B A' B' Q : SquareMatrix ι L)
    (v v' : ι → L) (hb : MonomialBasis r s A B v)
    (hA : A' * Q = Q * A) (hB : B' * Q = Q * B) (hv : v' = Q.mulVec v) :
    ∀ i j, Q i j = ((A' ^ r j * B' ^ s j).mulVec v') i := by
  intro i j
  have hpa : Q * A ^ r j = A' ^ r j * Q := (SemiconjBy.pow_right hA.symm _)
  have hpb : Q * B ^ s j = B' ^ s j * Q := (SemiconjBy.pow_right hB.symm _)
  have hm : (A' ^ r j * B' ^ s j) * Q = Q * (A ^ r j * B ^ s j) := by
    rw [mul_assoc, ← hpb, ← mul_assoc, ← hpa, mul_assoc]
  rw [hv, Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, hb j,
    Matrix.mulVec_single]
  simp
theorem pow_mem (F : IntermediateField K L) (A : SquareMatrix ι L)
    (hA : ∀ i j, A i j ∈ F) (r : ℕ) : ∀ i j, (A ^ r) i j ∈ F := by
  induction r with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ r hr =>
    rw [pow_succ]
    exact MatrixSubfield.mul_mem F _ _ hr hA
omit [DecidableEq ι] in
theorem mulVec_mem (F : IntermediateField K L) (A : SquareMatrix ι L) (v : ι → L)
    (hA : ∀ i j, A i j ∈ F) (hv : ∀ i, v i ∈ F) : ∀ i, A.mulVec v i ∈ F := by
  intro i
  exact F.sum_mem fun j _ => F.mul_mem (hA i j) (hv j)
theorem frame_mem (F : IntermediateField K L) (r s : ι → ℕ)
    (A B A' B' Q : SquareMatrix ι L) (v v' : ι → L)
    (hb : MonomialBasis r s A B v)
    (hA : A' * Q = Q * A) (hB : B' * Q = Q * B) (hv : v' = Q.mulVec v)
    (hAF : ∀ i j, A' i j ∈ F) (hBF : ∀ i j, B' i j ∈ F) (hvF : ∀ i, v' i ∈ F) :
    ∀ i j, Q i j ∈ F := by
  intro i j
  rw [recover_frame r s A B A' B' Q v v' hb hA hB hv i j]
  exact mulVec_mem F _ _ (MatrixSubfield.mul_mem F _ _
    (pow_mem F A' hAF (r j)) (pow_mem F B' hBF (s j))) hvF i
theorem original_mem (F : IntermediateField K L)
    (A B A' B' : SquareMatrix ι L) (Q : (SquareMatrix ι L)ˣ) (v v' : ι → L)
    (hA : A' * (Q : SquareMatrix ι L) = (Q : SquareMatrix ι L) * A)
    (hB : B' * (Q : SquareMatrix ι L) = (Q : SquareMatrix ι L) * B)
    (hv : v' = (Q : SquareMatrix ι L).mulVec v)
    (hQF : ∀ i j, (Q : SquareMatrix ι L) i j ∈ F)
    (hAF : ∀ i j, A' i j ∈ F) (hBF : ∀ i j, B' i j ∈ F) (hvF : ∀ i, v' i ∈ F) :
    (∀ i j, A i j ∈ F) ∧ (∀ i j, B i j ∈ F) ∧ (∀ i, v i ∈ F) := by
  have hQiF := MatrixSubfield.unit_inv_mem F Q hQF
  have he (M M' : SquareMatrix ι L) (hM : M' * (Q : SquareMatrix ι L) = (Q : SquareMatrix ι L) * M) :
      M = (↑Q⁻¹ : SquareMatrix ι L) * (M' * (Q : SquareMatrix ι L)) := by
    rw [hM, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [he A A' hA]
    exact MatrixSubfield.mul_mem F _ _ hQiF (MatrixSubfield.mul_mem F _ _ hAF hQF)
  · rw [he B B' hB]
    exact MatrixSubfield.mul_mem F _ _ hQiF (MatrixSubfield.mul_mem F _ _ hBF hQF)
  · have hev : v = (↑Q⁻¹ : SquareMatrix ι L).mulVec v' := by
      rw [hv, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [hev]
    exact mulVec_mem F _ _ hQiF hvF
end CyclicFrames
namespace CyclicFrames
open Matrix
variable {K L ι : Type*} [Field K] [Field L] [Fintype ι] [DecidableEq ι]
theorem MonomialBasis.map (f : K →+* L) {r s : ι → ℕ}
    {A B : SquareMatrix ι K} {v : ι → K} (h : MonomialBasis r s A B v) :
    MonomialBasis r s (A.map f) (B.map f) (f ∘ v) := by
  intro i
  have hh := congrArg (fun w : ι → K => f ∘ w) (h i)
  ext j
  have hj := congrFun hh j
  change f (((A ^ r i * B ^ s i).mulVec v) j) = f ((Pi.single i (1 : K) : ι → K) j) at hj
  rw [RingHom.map_mulVec, Matrix.map_mul] at hj
  have hpa : (A ^ r i).map f = (A.map f) ^ r i := (f.mapMatrix.map_pow A _)
  have hpb : (B ^ s i).map f = (B.map f) ^ s i := (f.mapMatrix.map_pow B _)
  rw [hpa, hpb] at hj
  rw [hj]
  by_cases hij : j = i
  · subst j
    simp
  · simp [hij]
def conjugation (Q : (SquareMatrix ι L)ˣ) : SquareMatrix ι L →+* SquareMatrix ι L where
  toFun A := (Q : SquareMatrix ι L) * A * (↑Q⁻¹ : SquareMatrix ι L)
  map_zero' := by simp
  map_one' := by simp
  map_add' A B := by simp only [mul_add, add_mul]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [← mul_assoc (↑Q⁻¹ : SquareMatrix ι L) (↑Q : SquareMatrix ι L),
      Units.inv_mul, one_mul]
theorem conjugation_intertwines (Q : (SquareMatrix ι L)ˣ) (A : SquareMatrix ι L) :
    conjugation Q A * (Q : SquareMatrix ι L) = (Q : SquareMatrix ι L) * A := by
  change ((Q : SquareMatrix ι L) * A * (↑Q⁻¹ : SquareMatrix ι L)) *
    (Q : SquareMatrix ι L) = (Q : SquareMatrix ι L) * A
  rw [mul_assoc, Units.inv_mul, mul_one]
end CyclicFrames
namespace PunctualCharts
open Matrix Algebra CyclicFrames
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
def tripleEntries {n : ℕ} (A B : Matrix (Fin n) (Fin n) L) (v : Fin n → L) : Set L :=
  (range fun ij : Fin n × Fin n => A ij.1 ij.2) ∪
  (range fun ij : Fin n × Fin n => B ij.1 ij.2) ∪ range v
theorem generated_chart_field_bound {n : ℕ} (hn : 0 < n)
    (r s : Fin n → ℕ) (A B : Matrix (Fin n) (Fin n) L) (v : Fin n → L)
    (hA : IsNilpotent A) (hB : IsNilpotent B) (hAB : A * B = B * A)
    (hb : MonomialBasis r s A B v)
    (hgen : IntermediateField.adjoin K (tripleEntries A B v) = ⊤) :
    trdeg K L ≤ (n - 1 : ℕ) := by
  classical
  let T := GenericMatrix.FunctionField L n
  let f := algebraMap L T
  let Q := GenericMatrix.genericUnit L n
  let A₀ : Matrix (Fin n) (Fin n) T := A.map f
  let B₀ : Matrix (Fin n) (Fin n) T := B.map f
  let v₀ : Fin n → T := f ∘ v
  let A' := conjugation Q A₀
  let B' := conjugation Q B₀
  let v' := (Q : Matrix (Fin n) (Fin n) T).mulVec v₀
  have hA' : IsNilpotent A' := (hA.map f.mapMatrix).map (conjugation Q)
  have hB' : IsNilpotent B' := (hB.map f.mapMatrix).map (conjugation Q)
  have hAB' : A' * B' = B' * A' := by
    exact ((Commute.map (show Commute A B from hAB) f.mapMatrix).map (conjugation Q)).eq
  obtain ⟨F, hF, hAF, hBF⟩ := CommutingPairs.nilpotent_pair_field_bound (K := K) hn A' B'
    hA' hB' hAB'
  obtain ⟨E, hFE, hE, hvE⟩ := FieldParameters.extend_field F hF v'
  have hAE : ∀ i j, A' i j ∈ E := fun i j => hFE (hAF i j)
  have hBE : ∀ i j, B' i j ∈ E := fun i j => hFE (hBF i j)
  have hb₀ : MonomialBasis r s A₀ B₀ v₀ := hb.map f
  have hAQ := conjugation_intertwines Q A₀
  have hBQ := conjugation_intertwines Q B₀
  have hQE : ∀ i j, (Q : Matrix (Fin n) (Fin n) T) i j ∈ E :=
    frame_mem E r s A₀ B₀ A' B' Q v₀ v' hb₀ hAQ hBQ rfl hAE hBE hvE
  obtain ⟨hA₀E, hB₀E, hv₀E⟩ := original_mem E A₀ B₀ A' B' Q v₀ v' hAQ hBQ
    rfl hQE hAE hBE hvE
  have hc : ∀ x : L, algebraMap L T x ∈ E := by
    have hle : IntermediateField.adjoin K (tripleEntries A B v) ≤
        IntermediateField.comap (toAlgHom K L T) E := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro x ((⟨⟨i,j⟩, rfl⟩ | ⟨⟨i,j⟩, rfl⟩) | ⟨i, rfl⟩)
      · exact hA₀E i j
      · exact hB₀E i j
      · exact hv₀E i
    rw [hgen] at hle
    exact fun x => hle (IntermediateField.mem_top)
  have htop : E = ⊤ := GenericMatrix.field_eq_top_of_mem L n K E hc (by
    simpa only [Q, GenericMatrix.genericUnit_val] using hQE)
  have hT : trdeg K T ≤ (n * n - 1 + n : ℕ) := by
    rw [htop, (IntermediateField.topEquiv (F := K) (E := T)).trdeg_eq] at hE
    exact hE
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr
    (algebraMap K L).injective
  have : FaithfulSMul L T := (faithfulSMul_iff_algebraMap_injective L T).mpr
    (algebraMap L T).injective
  rw [← trdeg_add_eq K L, GenericMatrix.relative_trdeg] at hT
  have heq : n * n - 1 + n = (n - 1) + n * n := by
    have hp : 0 < n * n := Nat.mul_pos hn hn
    omega
  rw [heq, Nat.cast_add] at hT
  exact (Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.natCast_lt_aleph0)).mp hT
end PunctualCharts
namespace PunctualCharts
open Matrix Algebra CyclicFrames
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
theorem chart_field_bound {n : ℕ} (hn : 0 < n)
    (r s : Fin n → ℕ) (A B : Matrix (Fin n) (Fin n) L) (v : Fin n → L)
    (hA : IsNilpotent A) (hB : IsNilpotent B) (hAB : A * B = B * A)
    (hb : MonomialBasis r s A B v) :
    ∃ F : IntermediateField K L,
      trdeg K F ≤ (n - 1 : ℕ) ∧
      (∀ i j, A i j ∈ F) ∧ (∀ i j, B i j ∈ F) ∧ (∀ i, v i ∈ F) := by
  classical
  let F := IntermediateField.adjoin K (tripleEntries A B v)
  have hAF : ∀ i j, A i j ∈ F := fun i j => IntermediateField.subset_adjoin K _
    (Or.inl (Or.inl (mem_range_self (i,j))))
  have hBF : ∀ i j, B i j ∈ F := fun i j => IntermediateField.subset_adjoin K _
    (Or.inl (Or.inr (mem_range_self (i,j))))
  have hvF : ∀ i, v i ∈ F := fun i => IntermediateField.subset_adjoin K _
    (Or.inr (mem_range_self i))
  let A₀ : Matrix (Fin n) (Fin n) F := fun i j => ⟨A i j, hAF i j⟩
  let B₀ : Matrix (Fin n) (Fin n) F := fun i j => ⟨B i j, hBF i j⟩
  let v₀ : Fin n → F := fun i => ⟨v i, hvF i⟩
  let f := (algebraMap F L).mapMatrix (m := Fin n)
  have hf : Injective f := by
    intro P Q h
    ext i j
    exact congrFun (congrFun h i) j
  have hfA : f A₀ = A := rfl
  have hfB : f B₀ = B := rfl
  have hA₀ : IsNilpotent A₀ := by
    obtain ⟨d, hd⟩ := hA
    refine ⟨d, hf ?_⟩
    rw [map_pow, hfA, map_zero, hd]
  have hB₀ : IsNilpotent B₀ := by
    obtain ⟨d, hd⟩ := hB
    refine ⟨d, hf ?_⟩
    rw [map_pow, hfB, map_zero, hd]
  have hAB₀ : A₀ * B₀ = B₀ * A₀ := by
    apply hf
    rw [map_mul, map_mul, hfA, hfB, hAB]
  have hb₀ : MonomialBasis r s A₀ B₀ v₀ := by
    intro i
    ext j
    have he := congrFun (hb i) j
    have hh := (algebraMap F L).map_mulVec (A₀ ^ r i * B₀ ^ s i) v₀ j
    have hp : (A₀ ^ r i * B₀ ^ s i).map (algebraMap F L) = A ^ r i * B ^ s i := by
      change f (A₀ ^ r i * B₀ ^ s i) = _
      rw [map_mul, map_pow, map_pow, hfA, hfB]
    rw [hp] at hh
    change algebraMap F L ((A₀ ^ r i * B₀ ^ s i).mulVec v₀ j) = _
    rw [hh]
    change ((A ^ r i * B ^ s i).mulVec v) j = _
    rw [he]
    by_cases hij : j = i
    · subst j
      simp
    · simp [hij]
  have hgen : IntermediateField.adjoin K (tripleEntries A₀ B₀ v₀) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [adjoin_map]
    have him : F.val '' tripleEntries A₀ B₀ v₀ = tripleEntries A B v := by
      simp only [tripleEntries, Set.image_union, ← range_comp]
      rfl
    rw [him]
    change F = (⊤ : IntermediateField K F).map F.val
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,hx⟩, IntermediateField.mem_top, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact x.property
  exact ⟨F, generated_chart_field_bound hn r s A₀ B₀ v₀ hA₀ hB₀ hAB₀ hb₀ hgen,
    hAF, hBF, hvF⟩
end PunctualCharts
end

section
namespace CurveParameters
open Matrix Algebra MvPolynomial CyclicFrames
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
omit [Infinite K] in
theorem support_field_bound (p : PlanePoly K) (hp : p ≠ 0)
    (x : Fin 2 → L) (hx : aeval x p = 0) :
    trdeg K (IntermediateField.adjoin K (range x)) ≤ (1 : Cardinal) := by
  have h := ParameterBounds.field_adjoin_trdeg_lt_of_relation x p hp hx
  apply Cardinal.lt_natCast_add_one_iff.mp
  convert h using 1
  norm_num
theorem extend_by_chart {p₀ n : ℕ} (F : IntermediateField K L)
    (hF : trdeg K F ≤ (p₀ : Cardinal))
    (p : PlanePoly K) (hp : p ≠ 0)
    (x : Fin 2 → L) (hx : aeval x p = 0) (hn : 0 < n)
    (r s : Fin n → ℕ) (A B : Matrix (Fin n) (Fin n) L) (v : Fin n → L)
    (hA : IsNilpotent A) (hB : IsNilpotent B) (hAB : A * B = B * A)
    (hb : MonomialBasis r s A B v) :
    ∃ E : IntermediateField K L,
      F ≤ E ∧ trdeg K E ≤ (p₀+n : ℕ) ∧
      (∀ i, x i ∈ E) ∧ (∀ i j, A i j ∈ E) ∧
      (∀ i j, B i j ∈ E) ∧ (∀ i, v i ∈ E) := by
  have : Infinite F := Infinite.of_injective (algebraMap K F) (algebraMap K F).injective
  let pF := MvPolynomial.map (algebraMap K F) p
  have hpF : pF ≠ 0 := by
    exact fun h => hp ((MvPolynomial.map_injective _ (algebraMap K F).injective)
      (by simpa only [map_zero] using h))
  have hxF : aeval (R := F) x pF = 0 := by
    change eval₂ (algebraMap F L) x (MvPolynomial.map (algebraMap K F) p) = 0
    rw [MvPolynomial.eval₂_map, ← algebraMap_eq K F L]
    exact hx
  let T := IntermediateField.adjoin F (range x)
  have : IsScalarTower K T L := of_algebraMap_eq' (by ext z; rfl)
  have : Infinite T := Infinite.of_injective (algebraMap K T) (algebraMap K T).injective
  have hT : trdeg F T ≤ (1 : Cardinal) := support_field_bound pF hpF x hxF
  obtain ⟨U,hU,hAU,hBU,hvU⟩ := PunctualCharts.chart_field_bound (K := T)
    hn r s A B v hA hB hAB hb
  have : FaithfulSMul T U := (faithfulSMul_iff_algebraMap_injective T U).mpr
    (algebraMap T U).injective
  let E := U.restrictScalars K
  have : FaithfulSMul K F := (faithfulSMul_iff_algebraMap_injective K F).mpr
    (algebraMap K F).injective
  have : FaithfulSMul F T := (faithfulSMul_iff_algebraMap_injective F T).mpr
    (algebraMap F T).injective
  have : FaithfulSMul K T := (faithfulSMul_iff_algebraMap_injective K T).mpr
    (algebraMap K T).injective
  have hFE : F ≤ E := by
    intro z hz
    exact U.algebraMap_mem (algebraMap F T ⟨z,hz⟩)
  have hxE : ∀ i, x i ∈ E := fun i =>
    U.algebraMap_mem ⟨x i, IntermediateField.subset_adjoin F _ (mem_range_self i)⟩
  refine ⟨E,hFE,?_,hxE,hAU,hBU,hvU⟩
  calc
    trdeg K E = trdeg K T + trdeg T U :=
      (trdeg_add_eq K T (A := U)).symm
    _ = (trdeg K F + trdeg F T) + trdeg T U := by
      rw [trdeg_add_eq K F (A := T)]
    _ ≤ ((p₀ : Cardinal) + 1) + (n-1 : ℕ) := add_le_add (add_le_add hF hT) hU
    _ = (p₀+n : ℕ) := by
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hn, ← Nat.cast_add]
end CurveParameters
namespace CurveParameters
open Matrix Algebra MvPolynomial CyclicFrames
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
structure LocalChart (p : PlanePoly K) where
  length : ℕ
  positive : 0 < length
  support : Fin 2 → L
  on_curve : aeval support p = 0
  r : Fin length → ℕ
  s : Fin length → ℕ
  A : Matrix (Fin length) (Fin length) L
  B : Matrix (Fin length) (Fin length) L
  v : Fin length → L
  nilA : IsNilpotent A
  nilB : IsNilpotent B
  commutes : A * B = B * A
  basis_eq : MonomialBasis r s A B v
namespace LocalChart
variable {p : PlanePoly K}
def InField (D : LocalChart (L := L) p) (F : IntermediateField K L) : Prop :=
  (∀ i, D.support i ∈ F) ∧ (∀ i j, D.A i j ∈ F) ∧
  (∀ i j, D.B i j ∈ F) ∧ (∀ i, D.v i ∈ F)
theorem InField.mono {D : LocalChart (L := L) p} {F E : IntermediateField K L}
    (h : D.InField F) (hFE : F ≤ E) : D.InField E :=
  ⟨fun i => hFE (h.1 i),fun i j => hFE (h.2.1 i j),
    fun i j => hFE (h.2.2.1 i j),fun i => hFE (h.2.2.2 i)⟩
theorem extend [Infinite K] (D : LocalChart (L := L) p) (hp : p ≠ 0)
    {b : ℕ} (F : IntermediateField K L) (hF : trdeg K F ≤ (b : Cardinal)) :
    ∃ E : IntermediateField K L,
      F ≤ E ∧ trdeg K E ≤ (b + D.length : ℕ) ∧ D.InField E :=
  extend_by_chart F hF p hp D.support D.on_curve D.positive D.r D.s D.A D.B D.v
    D.nilA D.nilB D.commutes D.basis_eq
end LocalChart
theorem extend_by_finite_family [Infinite K] {κ : Type*}
    {p : PlanePoly K} (hp : p ≠ 0)
    (D : κ → LocalChart (L := L) p) (t : Finset κ)
    {b : ℕ} (F : IntermediateField K L) (hF : trdeg K F ≤ (b : Cardinal)) :
    ∃ E : IntermediateField K L,
      F ≤ E ∧ trdeg K E ≤ (b + ∑ i ∈ t, (D i).length : ℕ) ∧
      ∀ i ∈ t, (D i).InField E := by
  classical
  induction t using Finset.induction_on generalizing b F with
  | empty =>
    exact ⟨F,le_rfl,by simpa using hF,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨T,hFT,hT,hDT⟩ := (D i).extend hp F hF
    obtain ⟨E,hTE,hE,hDE⟩ := ih T hT
    refine ⟨E,hFT.trans hTE,?_,?_⟩
    · simpa only [Finset.sum_insert hi, Nat.add_assoc] using hE
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjt
      · subst j
        exact hDT.mono hTE
      · exact hDE j hjt
end CurveParameters
namespace FiniteAlgebras
open Module
variable (L R : Type*) [Field L] [CommRing R] [Algebra L R] [Module.Finite L R]
include L in
theorem artinian : IsArtinianRing R := isArtinian_of_tower L inferInstance
theorem maximal_power_ne_top (m : MaximalSpectrum R) {e : ℕ} (he : 0 < e) :
    m.asIdeal ^ e ≠ ⊤ := by
  intro h
  exact m.isMaximal.ne_top (top_le_iff.mp (h ▸ Ideal.pow_le_self he.ne'))
end FiniteAlgebras
namespace FiniteAlgebras
open Module MvPolynomial
variable (L R : Type*) [Field L] [CommRing R] [Algebra L R]
  [Module.Finite L R] [IsAlgClosed L]
def residueEquiv (m : MaximalSpectrum R) :
    L ≃ₐ[L] R ⧸ m.asIdeal := by
  have : m.asIdeal.IsMaximal := m.isMaximal
  let _ : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  exact AlgEquiv.ofBijective (ofId L (R ⧸ m.asIdeal))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
def residue (m : MaximalSpectrum R) : R →ₐ[L] L :=
  (residueEquiv L R m).symm.toAlgHom.comp (Ideal.Quotient.mkₐ L m.asIdeal)
theorem sub_residue_mem (m : MaximalSpectrum R) (x : R) :
    x - algebraMap L R (residue L R m x) ∈ m.asIdeal := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  change Ideal.Quotient.mk m.asIdeal x - residueEquiv L R m
    ((residueEquiv L R m).symm (Ideal.Quotient.mk m.asIdeal x)) = 0
  rw [AlgEquiv.apply_symm_apply, sub_self]
theorem residue_nilpotent (m : MaximalSpectrum R) (e : ℕ) (x : R) :
    IsNilpotent (Ideal.Quotient.mk (m.asIdeal ^ e) x -
      algebraMap L (R ⧸ m.asIdeal ^ e) (residue L R m x)) := by
  refine ⟨e,?_⟩
  change (Ideal.Quotient.mk (m.asIdeal ^ e)
    (x - algebraMap L R (residue L R m x))) ^ e = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (sub_residue_mem L R m x) e
def supportPoint (q : PlanePoly L →ₐ[L] R)
    (m : MaximalSpectrum R) : Fin 2 → L := fun i => residue L R m (q (X i))
theorem supportPoint_on_curve (q : PlanePoly L →ₐ[L] R)
    (m : MaximalSpectrum R) (p : PlanePoly L) (hp : q p = 0) :
    aeval (supportPoint L R q m) p = 0 := by
  have h : (residue L R m).comp q = aeval (supportPoint L R q m) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, supportPoint]
  rw [← h, AlgHom.comp_apply, hp, map_zero]
end FiniteAlgebras
namespace PlaneTranslations
open MvPolynomial
variable {L : Type*} [CommRing L]
def translate (a : Fin 2 → L) :
    PlanePoly L →ₐ[L] PlanePoly L :=
  aeval fun i => X i + C (a i)
@[simp] theorem translate_X (a : Fin 2 → L) (i : Fin 2) :
    translate a (X i) = X i + C (a i) := aeval_X _ _
@[simp] theorem translate_C (a : Fin 2 → L) (c : L) :
    translate a (C c) = C c := by exact (translate a).commutes c
theorem translate_comp (a b : Fin 2 → L) :
    (translate a).comp (translate b) = translate (a+b) := by
  ext i
  simp only [AlgHom.comp_apply, translate_X, map_add, translate_C, Pi.add_apply, map_add]
  simp only [add_assoc]
def equivalence (a : Fin 2 → L) :
    PlanePoly L ≃ₐ[L] PlanePoly L :=
  AlgEquiv.ofAlgHom (translate a) (translate (-a))
    (by rw [translate_comp]; ext i; simp)
    (by rw [translate_comp]; ext i; simp)
end PlaneTranslations
namespace FinitePlaneFrames
open MvPolynomial Module Matrix
variable {L S : Type*} [Field L] [CommRing S] [Algebra L S]
def representation {n : ℕ} (b : Basis (Fin n) L S) :
    S →ₐ[L] Matrix (Fin n) (Fin n) L :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (lmul L S)
def unitVector {n : ℕ} (b : Basis (Fin n) L S) : Fin n → L := b.equivFun 1
theorem action_on_unit {n : ℕ} (b : Basis (Fin n) L S) (x : S) :
    (representation b x).mulVec (unitVector b) = b.equivFun x := by
  change ((toMatrix b b) (lmul L S x)).mulVec
    (fun i => b.repr 1 i) = _
  rw [LinearMap.toMatrix_mulVec_repr]
  simp only [Basis.equivFun_apply]
  change (fun i => b.repr (x * 1) i) = _
  rw [mul_one]
theorem exists_monomial_basis [Module.Finite L S]
    (q : PlanePoly L →ₐ[L] S) (hq : Surjective q) :
    ∃ (b : Basis (Fin (finrank L S)) L S) (r s : Fin (finrank L S) → ℕ),
      ∀ i, b i = q (X 0 ^ r i * X 1 ^ s i) := by
  classical
  let μ := q.toLinearMap ∘ (basisMonomials (Fin 2) L)
  have hsp : Submodule.span L (range μ) = ⊤ := by
    rw [show range μ = q.toLinearMap '' range (basisMonomials (Fin 2) L) from
      range_comp _ _]
    rw [← Submodule.map_span, (basisMonomials (Fin 2) L).span_eq,
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hq
  have hdim : finrank L (Submodule.span L (range μ)) = finrank L S := by
    rw [hsp, finrank_top]
  obtain ⟨f,hmem,hspan,hind⟩ : ∃ f : Fin (finrank L S) → S,
      (∀ i, f i ∈ range μ) ∧ Submodule.span L (range f) = ⊤ ∧
        LinearIndependent L f := by
    have he := Submodule.exists_fun_fin_finrank_span_eq L (range μ)
    rw [hdim] at he
    simpa only [hsp] using he
  choose e he using hmem
  let b := Basis.mk hind (le_of_eq hspan.symm)
  refine ⟨b,fun i => e i 0,fun i => e i 1,?_⟩
  intro i
  rw [show b i = f i from Basis.mk_apply hind (le_of_eq hspan.symm) i, ← he i]
  change q (monomial (e i) 1) = _
  congr 1
  rw [MvPolynomial.monomial_eq, map_one, one_mul, prod_fintype]
  · simp only [Fin.prod_univ_two]
  · simp
end FinitePlaneFrames
namespace FiniteAlgebras
open Module MvPolynomial Matrix FinitePlaneFrames
variable (L R : Type*) [Field L] [CommRing R] [Algebra L R]
  [Module.Finite L R] [IsAlgClosed L]
def localHom (q : PlanePoly L →ₐ[L] R)
    (m : MaximalSpectrum R) (e : ℕ) :
    PlanePoly L →ₐ[L] R ⧸ m.asIdeal ^ e :=
  (Ideal.Quotient.mkₐ L (m.asIdeal ^ e)).comp q
def shiftedLocalHom (q : PlanePoly L →ₐ[L] R)
    (m : MaximalSpectrum R) (e : ℕ) :
    PlanePoly L →ₐ[L] R ⧸ m.asIdeal ^ e :=
  (localHom L R q m e).comp (PlaneTranslations.translate (-supportPoint L R q m))
theorem shiftedLocalHom_X (q : PlanePoly L →ₐ[L] R)
    (m : MaximalSpectrum R) (e : ℕ) (i : Fin 2) :
    shiftedLocalHom L R q m e (X i) = localHom L R q m e (X i) -
      algebraMap L (R ⧸ m.asIdeal ^ e) (supportPoint L R q m i) := by
  simp only [shiftedLocalHom, AlgHom.comp_apply, PlaneTranslations.translate_X,
    map_add, Pi.neg_apply, map_neg]
  rw [show (localHom L R q m e) (C (supportPoint L R q m i)) =
    algebraMap L (R ⧸ m.asIdeal ^ e) (supportPoint L R q m i) from
      (localHom L R q m e).commutes _]
  exact (sub_eq_add_neg _ _).symm
theorem shiftedLocalHom_surjective (q : PlanePoly L →ₐ[L] R)
    (hq : Surjective q) (m : MaximalSpectrum R) (e : ℕ) :
    Surjective (shiftedLocalHom L R q m e) :=
  Ideal.Quotient.mk_surjective.comp (hq.comp
    (PlaneTranslations.equivalence (-supportPoint L R q m)).surjective)
theorem shiftedLocalHom_X_nilpotent (q : PlanePoly L →ₐ[L] R)
    (m : MaximalSpectrum R) (e : ℕ) (i : Fin 2) :
    IsNilpotent (shiftedLocalHom L R q m e (X i)) := by
  rw [shiftedLocalHom_X]
  exact residue_nilpotent L R m e (q (X i))
omit [IsAlgClosed L] in
theorem local_length_pos (m : MaximalSpectrum R) {e : ℕ} (he : 0 < e) :
    0 < finrank L (R ⧸ m.asIdeal ^ e) := by
  have : Nontrivial (R ⧸ m.asIdeal ^ e) :=
    Ideal.Quotient.nontrivial_iff.mpr (maximal_power_ne_top R m he)
  exact finrank_pos
theorem local_monomial_chart (q : PlanePoly L →ₐ[L] R)
    (hq : Surjective q) (m : MaximalSpectrum R) (e : ℕ) :
    ∃ (b : Basis (Fin (finrank L (R ⧸ m.asIdeal ^ e))) L (R ⧸ m.asIdeal ^ e))
      (r s : Fin (finrank L (R ⧸ m.asIdeal ^ e)) → ℕ),
      CyclicFrames.MonomialBasis r s
        (representation b (shiftedLocalHom L R q m e (X 0)))
        (representation b (shiftedLocalHom L R q m e (X 1))) (unitVector b) := by
  obtain ⟨b,r,s,hb⟩ := FinitePlaneFrames.exists_monomial_basis
    (shiftedLocalHom L R q m e) (shiftedLocalHom_surjective L R q hq m e)
  refine ⟨b,r,s,?_⟩
  intro i
  have h : (representation b (shiftedLocalHom L R q m e (X 0))) ^ r i *
      (representation b (shiftedLocalHom L R q m e (X 1))) ^ s i =
      representation b (shiftedLocalHom L R q m e (X 0 ^ r i * X 1 ^ s i)) := by
    simp only [map_mul, map_pow]
  rw [h, action_on_unit, ← hb i]
  ext j
  simpa only [Pi.single_apply, eq_comm] using b.equivFun_self i j
end FiniteAlgebras
namespace FiniteAlgebras
open Module
variable (L R : Type*) [Field L] [CommRing R] [Algebra L R] [Module.Finite L R]
theorem exists_canonical_local_power_decomposition :
    ∃ e : ℕ, 0 < e ∧ ∃ E : R ≃ₐ[L] ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal ^ e,
      ∀ x m, E x m = Ideal.Quotient.mk (m.asIdeal ^ e) x := by
  have : IsArtinianRing R := artinian L R
  obtain ⟨e,he⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
  have he' : nilradical R ^ (e+1) = ⊥ := by rw [pow_succ, he]; simp
  let E := ((AlgEquiv.quotientBot R R).symm.trans
    ((Ideal.quotientEquivAlgOfEq R he'.symm).trans
      (IsArtinianRing.quotNilradicalPowEquivPi R (e+1)))).restrictScalars L
  exact ⟨e+1, Nat.zero_lt_succ e, E, fun _ _ => rfl⟩
end FiniteAlgebras
namespace BasisFieldRecovery
open Module Matrix
variable {K L S ι κ : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup S] [Module L S] [Fintype ι] [Fintype κ]
omit [Fintype ι] in
theorem repr_mem (F : IntermediateField K L) (b : Basis ι L S) (c : Basis κ L S)
    (hbc : ∀ i j, c.repr (b j) i ∈ F) (x : S) (hx : ∀ i, c.repr x i ∈ F) :
    ∀ j, b.repr x j ∈ F := by
  classical
  let e := b.indexEquiv c
  let b' := b.reindex e
  let P : (Matrix κ κ L)ˣ :=
    ⟨c.toMatrix b', b'.toMatrix c,
      c.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip c⟩
  have hP : ∀ i j, (P : Matrix κ κ L) i j ∈ F := by
    intro i j
    simpa only [P, Units.val_mk, b', Basis.toMatrix_apply, Basis.reindex_apply] using hbc i (e.symm j)
  have hI := MatrixSubfield.unit_inv_mem F P hP
  have hb'x : ∀ j, b'.repr x j ∈ F := by
    intro j
    rw [← c.toMatrix_mulVec_repr b' x]
    exact F.sum_mem fun i _ => F.mul_mem (hI j i) (hx i)
  intro j
  have h := hb'x (e j)
  simpa only [b', Basis.repr_reindex, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply] using h
end BasisFieldRecovery
namespace MatrixSubfield
open Matrix
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
theorem pow_mem (F : IntermediateField K L) (A : SquareMatrix ι L)
    (hA : ∀ i j, A i j ∈ F) (r : ℕ) : ∀ i j, (A ^ r) i j ∈ F := by
  induction r with
  | zero => intro i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  | succ r ih => simpa only [pow_succ] using mul_mem F (A^r) A ih hA
omit [DecidableEq ι] in
theorem mulVec_mem (F : IntermediateField K L) (A : SquareMatrix ι L) (v : ι → L)
    (hA : ∀ i j, A i j ∈ F) (hv : ∀ i, v i ∈ F) :
    ∀ i, (A.mulVec v) i ∈ F := by
  intro i
  exact F.sum_mem fun j _ => F.mul_mem (hA i j) (hv j)
end MatrixSubfield
end

section
namespace FinitePlaneFrames
open Module Matrix MvPolynomial
variable {K L S : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing S] [Algebra L S]
theorem monomial_coordinates_mem {n : ℕ} (F : IntermediateField K L)
    (q : PlanePoly L →ₐ[L] S) (b : Basis (Fin n) L S)
    (hA : ∀ i j, representation b (q (X 0)) i j ∈ F)
    (hB : ∀ i j, representation b (q (X 1)) i j ∈ F)
    (hv : ∀ i, unitVector b i ∈ F) (r s : ℕ) :
    ∀ i, b.repr (q (X 0 ^ r * X 1 ^ s)) i ∈ F := by
  have h := MatrixSubfield.mulVec_mem F
    ((representation b (q (X 0))) ^ r * (representation b (q (X 1))) ^ s)
    (unitVector b)
    (MatrixSubfield.mul_mem F _ _ (MatrixSubfield.pow_mem F _ hA r)
      (MatrixSubfield.pow_mem F _ hB s)) hv
  have he : (representation b (q (X 0))) ^ r * (representation b (q (X 1))) ^ s =
      representation b (q (X 0 ^ r * X 1 ^ s)) := by simp only [map_mul,map_pow]
  simpa only [he, action_on_unit, Basis.equivFun_apply] using h
theorem unshifted_representation_mem {n : ℕ} (F : IntermediateField K L)
    (b : Basis (Fin n) L S) (x : S) (a : L) (ha : a ∈ F)
    (h : ∀ i j, representation b (x - algebraMap L S a) i j ∈ F) :
    ∀ i j, representation b x i j ∈ F := by
  have he : representation b x = representation b (x - algebraMap L S a) +
      algebraMap L (Matrix (Fin n) (Fin n) L) a := by
    rw [map_sub, AlgHom.commutes, sub_add_cancel]
  intro i j
  rw [he, Matrix.add_apply]
  refine F.add_mem (h i j) ?_
  change (scalar (Fin n) a) i j ∈ F
  by_cases hij : i = j
  · subst j; simpa using ha
  · simp [scalar, diagonal, hij]
end FinitePlaneFrames
namespace FiniteAlgebras
open Module MvPolynomial Matrix FinitePlaneFrames CurveParameters
universe u
variable {K L : Type u} {R : Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R] [Module.Finite L R] [IsAlgClosed L]
def localChart (q : PlanePoly L →ₐ[L] R)
    (p : PlanePoly K) (hpq : q (p.map (algebraMap K L)) = 0)
    (m : MaximalSpectrum R) (e : ℕ) (he : 0 < e)
    (b : Basis (Fin (finrank L (R ⧸ m.asIdeal ^ e))) L (R ⧸ m.asIdeal ^ e))
    (r s : Fin (finrank L (R ⧸ m.asIdeal ^ e)) → ℕ)
    (hb : CyclicFrames.MonomialBasis r s
      (representation b (shiftedLocalHom L R q m e (X 0)))
      (representation b (shiftedLocalHom L R q m e (X 1))) (unitVector b)) :
    LocalChart (L := L) p where
  length := finrank L (R ⧸ m.asIdeal ^ e)
  positive := local_length_pos L R m he
  support := supportPoint L R q m
  on_curve := by
    have h := supportPoint_on_curve L R q m (p.map (algebraMap K L)) hpq
    simpa only [aeval_def, eval₂_map, Algebra.algebraMap_self, RingHom.id_comp] using h
  r := r
  s := s
  A := representation b (shiftedLocalHom L R q m e (X 0))
  B := representation b (shiftedLocalHom L R q m e (X 1))
  v := unitVector b
  nilA := (shiftedLocalHom_X_nilpotent L R q m e 0).map (representation b)
  nilB := (shiftedLocalHom_X_nilpotent L R q m e 1).map (representation b)
  commutes := by
    have h := congrArg (representation b) (mul_comm
      (shiftedLocalHom L R q m e (X 0)) (shiftedLocalHom L R q m e (X 1)))
    simpa only [map_mul] using h
  basis_eq := hb
theorem local_monomial_coordinates_mem (F : IntermediateField K L)
    (q : PlanePoly L →ₐ[L] R)
    (p : PlanePoly K) (hpq : q (p.map (algebraMap K L)) = 0)
    (m : MaximalSpectrum R) (e : ℕ) (he : 0 < e)
    (b : Basis (Fin (finrank L (R ⧸ m.asIdeal ^ e))) L (R ⧸ m.asIdeal ^ e))
    (r s : Fin (finrank L (R ⧸ m.asIdeal ^ e)) → ℕ)
    (hb : CyclicFrames.MonomialBasis r s
      (representation b (shiftedLocalHom L R q m e (X 0)))
      (representation b (shiftedLocalHom L R q m e (X 1))) (unitVector b))
    (hF : (localChart q p hpq m e he b r s hb).InField F) (r' s' : ℕ) :
    ∀ i, b.repr (localHom L R q m e (X 0 ^ r' * X 1 ^ s')) i ∈ F := by
  apply monomial_coordinates_mem F (localHom L R q m e) b _ _ hF.2.2.2 r' s'
  · apply unshifted_representation_mem F b _ (supportPoint L R q m 0) (hF.1 0)
    have h : ∀ i j, representation b (shiftedLocalHom L R q m e (X 0)) i j ∈ F := hF.2.1
    simpa only [shiftedLocalHom_X] using h
  · apply unshifted_representation_mem F b _ (supportPoint L R q m 1) (hF.1 1)
    have h : ∀ i j, representation b (shiftedLocalHom L R q m e (X 1)) i j ∈ F := hF.2.2.1
    simpa only [shiftedLocalHom_X] using h
end FiniteAlgebras
namespace CurveQuotientParameters
open Module Matrix MvPolynomial FiniteAlgebras FinitePlaneFrames CurveParameters
universe u
variable {K L R : Type u} [Field K] [Field L] [Algebra K L]
  [Infinite K] [IsAlgClosed L] [CommRing R] [Algebra L R] [Module.Finite L R]
theorem chart_field_bound (p : PlanePoly K) (hp : p ≠ 0)
    (q : PlanePoly L →ₐ[L] R) (hq : Surjective q)
    (hpq : q (p.map (algebraMap K L)) = 0)
    {n : ℕ} (b₀ : Basis (Fin n) L R) (r₀ s₀ : Fin n → ℕ)
    (hb₀ : ∀ i, b₀ i = q (X 0 ^ r₀ i * X 1 ^ s₀ i)) :
    ∃ F : IntermediateField K L,
      trdeg K F ≤ (finrank L R : Cardinal) ∧
      (∀ i j, representation b₀ (q (X 0)) i j ∈ F) ∧
      (∀ i j, representation b₀ (q (X 1)) i j ∈ F) ∧
      (∀ i, unitVector b₀ i ∈ F) := by
  classical
  have : IsArtinianRing R := artinian L R
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  obtain ⟨e, he, E, hE⟩ := exists_canonical_local_power_decomposition L R
  choose b r s hb using fun m => local_monomial_chart L R q hq m e
  let D : MaximalSpectrum R → LocalChart (L := L) p := fun m =>
    localChart q p hpq m e he (b m) (r m) (s m) (hb m)
  have hbot : trdeg K (⊥ : IntermediateField K L) ≤ (0 : Cardinal) := by
    rw [trdeg_eq_zero]
  obtain ⟨F, _, hF, hDF⟩ := extend_by_finite_family hp D univ
    (⊥ : IntermediateField K L) hbot
  have hdF : ∀ m, (D m).InField F := fun m => hDF m (mem_univ m)
  have hlen : finrank L R = ∑ m : MaximalSpectrum R, finrank L (R ⧸ m.asIdeal ^ e) := by
    rw [E.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  have hdeg : trdeg K F ≤ (finrank L R : Cardinal) := by
    rw [hlen]
    simpa only [D, localChart, Nat.zero_add] using hF
  let w : R ≃ₗ[L] ((m : MaximalSpectrum R) × Fin (finrank L (R ⧸ m.asIdeal ^ e))) → L :=
    E.toLinearEquiv.trans ((LinearEquiv.piCongrRight fun m => (b m).equivFun).trans
      (LinearEquiv.piCurry L (fun (m : MaximalSpectrum R) (_ : Fin (finrank L (R ⧸ m.asIdeal ^ e))) => L)).symm)
  let c := Basis.ofEquivFun w
  have hmon (a d : ℕ) : ∀ i, c.repr (q (X 0 ^ a * X 1 ^ d)) i ∈ F := by
    intro i
    change (b i.1).repr (E (q (X 0 ^ a * X 1 ^ d)) i.1) i.2 ∈ F
    rw [hE]
    exact local_monomial_coordinates_mem F q p hpq i.1 e he
      (b i.1) (r i.1) (s i.1) (hb i.1) (hdF i.1) a d i.2
  have hbc : ∀ i j, c.repr (b₀ j) i ∈ F := by
    intro i j
    rw [hb₀]
    exact hmon (r₀ j) (s₀ j) i
  have hmon₀ (a d : ℕ) : ∀ i, b₀.repr (q (X 0 ^ a * X 1 ^ d)) i ∈ F :=
    BasisFieldRecovery.repr_mem F b₀ c hbc _ (hmon a d)
  refine ⟨F,hdeg,?_,?_,?_⟩
  · intro i j
    rw [show representation b₀ (q (X 0)) i j = b₀.repr (q (X 0) * b₀ j) i from
      LinearMap.toMatrixAlgEquiv_apply b₀ (lmul L R (q (X 0))) i j]
    have h : q (X 0) * b₀ j = q (X 0 ^ (r₀ j + 1) * X 1 ^ s₀ j) := by
      rw [hb₀, ← map_mul]
      congr 1
      ring
    rw [h]
    exact hmon₀ (r₀ j+1) (s₀ j) i
  · intro i j
    rw [show representation b₀ (q (X 1)) i j = b₀.repr (q (X 1) * b₀ j) i from
      LinearMap.toMatrixAlgEquiv_apply b₀ (lmul L R (q (X 1))) i j]
    have h : q (X 1) * b₀ j = q (X 0 ^ r₀ j * X 1 ^ (s₀ j+1)) := by
      rw [hb₀, ← map_mul]
      congr 1
      ring
    rw [h]
    exact hmon₀ (r₀ j) (s₀ j+1) i
  · intro i
    simpa only [pow_zero, one_mul, map_one, unitVector, Basis.equivFun_apply] using hmon₀ 0 0 i
end CurveQuotientParameters
namespace AdjugateAlgebra
open Polynomial Matrix Module
variable {K : Type*} [Field K] {k : ℕ}
@[simp] theorem planeMap_single (d : ℕ) (i : PlaneIndex d) :
    planeMap d (Pi.single i (1 : K)) =
      monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1) := by
  classical
  simp only [planeMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp
def rowCoordinateMap (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) :
    (PlaneIndex (k-1) → K) →ₗ[K] (K[X][X] ⧸ rowIdeal (pencilBase θ A)) :=
  (Ideal.Quotient.mkₐ K (rowIdeal (pencilBase θ A))).toLinearMap.comp (planeMap (k-1))
theorem rowCoordinateMap_bijective (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k) :
    Bijective (rowCoordinateMap θ A) := by
  classical
  have hinj : Injective (rowCoordinateMap θ A) := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro v hv
    have hmem : planeMap (k-1) v ∈ rowIdeal (pencilBase θ A) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hv
    have hz := rowIdeal_low_degree_zero θ hθ A hk hmem (totalDegreeLE_planeMap (k-1) v)
    funext i
    have hc := congrArg (fun p : K[X][X] => (p.coeff i.val.1.val).coeff
      (i.val.2.val-i.val.1.val-1)) hz
    simpa only [coeff_planeMap, coeff_zero, Pi.zero_apply] using hc
  refine ⟨hinj, LinearMap.range_eq_top.mp ?_⟩
  apply top_unique
  rw [← row_quotient_spanned θ hθ A hk]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨Pi.single i 1, ?_⟩
  simp [rowCoordinateMap]
def rowCoordinates (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k) :
    (PlaneIndex (k-1) → K) ≃ₗ[K] (K[X][X] ⧸ rowIdeal (pencilBase θ A)) :=
  LinearEquiv.ofBijective (rowCoordinateMap θ A) (rowCoordinateMap_bijective θ hθ A hk)
def rowBasis (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k) :
    Basis (PlaneIndex (k-1)) K (K[X][X] ⧸ rowIdeal (pencilBase θ A)) :=
  Basis.ofEquivFun (rowCoordinates θ hθ A hk).symm
@[simp] theorem rowBasis_apply (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k) (i : PlaneIndex (k-1)) :
    rowBasis θ hθ A hk i = (Ideal.Quotient.mkₐ K (rowIdeal (pencilBase θ A)))
      (monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1)) := by
  classical
  rw [rowBasis, Basis.coe_ofEquivFun]
  change rowCoordinateMap θ A (Pi.single i 1) = _
  simp [rowCoordinateMap]
theorem rowBasis_repr (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (hk : 0 < k)
    (P : K[X][X]) (hP : TotalDegreeLE P (k-1)) (i : PlaneIndex (k-1)) :
    (rowBasis θ hθ A hk).repr ((Ideal.Quotient.mkₐ K (rowIdeal (pencilBase θ A))) P) i =
      (P.coeff i.val.1.val).coeff (i.val.2.val-i.val.1.val-1) := by
  let E := rowCoordinates θ hθ A hk
  let q := Ideal.Quotient.mkₐ K (rowIdeal (pencilBase θ A))
  let v := E.symm (q P)
  have he : q (planeMap (k-1) v) = q P := E.apply_symm_apply (q P)
  have hm : planeMap (k-1) v - P ∈ rowIdeal (pencilBase θ A) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (planeMap (k-1) v - P) = 0
    rw [map_sub, he, sub_self]
  have hz := rowIdeal_low_degree_zero θ hθ A hk hm
    ((totalDegreeLE_planeMap (k-1) v).sub hP)
  have hh := congrArg (fun p : K[X][X] => (p.coeff i.val.1.val).coeff
    (i.val.2.val-i.val.1.val-1)) (sub_eq_zero.mp hz)
  change v i = _
  simpa only [coeff_planeMap] using hh
end AdjugateAlgebra
namespace Bivariate
open Polynomial
variable (K : Type*) [CommSemiring K]
def equivalence : PlanePoly K ≃ₐ[K] K[X][X] :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))
@[simp] theorem equivalence_X_zero :
    equivalence K (MvPolynomial.X 0) = (X : K[X][X]) := by
  simp [equivalence, MvPolynomial.finSuccEquiv_X_zero]
@[simp] theorem equivalence_X_one :
    equivalence K (MvPolynomial.X 1) = C (X : K[X]) := by
  change Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (Fin.succ 0))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [uniqueAlgEquiv]
@[simp] theorem equivalence_C (c : K) :
    equivalence K (MvPolynomial.C c) = C (C c) := (equivalence K).commutes c
variable {K} {L : Type*} [CommSemiring L]
def map (f : K →+* L) : K[X][X] →+* L[X][X] :=
  Polynomial.mapRingHom (Polynomial.mapRingHom f)
theorem equivalence_map (f : K →+* L) (p : PlanePoly K) :
    equivalence L (MvPolynomial.map f p) = map f (equivalence K p) := by
  have h : (equivalence L).toRingHom.comp (MvPolynomial.map f) =
      (map f).comp (equivalence K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [map]
    · intro i
      fin_cases i <;> simp [map]
  exact RingHom.congr_fun h p
@[simp] theorem equivalence_monomial (a b : ℕ) :
    equivalence K (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      monomial a (monomial b (1 : K)) := by
  simp only [map_mul, map_pow, equivalence_X_zero, equivalence_X_one]
  rw [← Polynomial.C_pow]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  exact mul_comm _ _
end Bivariate
namespace Bivariate
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
def InField (F : IntermediateField K L) (P : L[X][X]) : Prop :=
  ∀ a b, (P.coeff a).coeff b ∈ F
theorem inField_iff_lifts (F : IntermediateField K L) (P : L[X][X]) :
    InField F P ↔ ∃ Q : F[X][X], map F.val.toRingHom Q = P := by
  change (∀ a b, (P.coeff a).coeff b ∈ F) ↔
    ∃ Q : F[X][X], Polynomial.map (Polynomial.mapRingHom F.val.toRingHom) Q = P
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  constructor
  · intro h a
    have hp : P.coeff a ∈ Polynomial.lifts F.val.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro b
      exact ⟨⟨_,h a b⟩,rfl⟩
    exact (Polynomial.mem_lifts _).mp hp
  · intro h a b
    obtain ⟨Q,hQ⟩ := h a
    rw [← hQ]
    change (Polynomial.map F.val.toRingHom Q).coeff b ∈ F
    rw [Polynomial.coeff_map]
    exact (Q.coeff b).property
theorem InField.add {F : IntermediateField K L} {P Q : L[X][X]}
    (hP : InField F P) (hQ : InField F Q) : InField F (P+Q) := by
  intro a b
  simp only [coeff_add]
  exact F.add_mem (hP a b) (hQ a b)
theorem InField.sub {F : IntermediateField K L} {P Q : L[X][X]}
    (hP : InField F P) (hQ : InField F Q) : InField F (P-Q) := by
  intro a b
  simp only [coeff_sub]
  exact F.sub_mem (hP a b) (hQ a b)
theorem InField.mul {F : IntermediateField K L} {P Q : L[X][X]}
    (hP : InField F P) (hQ : InField F Q) : InField F (P*Q) := by
  obtain ⟨P',rfl⟩ := (inField_iff_lifts F P).mp hP
  obtain ⟨Q',rfl⟩ := (inField_iff_lifts F Q).mp hQ
  exact (inField_iff_lifts F _).mpr ⟨P'*Q', map_mul _ _ _⟩
theorem inField_map (F : IntermediateField K L) (P : K[X][X]) :
    InField F (map (algebraMap K L) P) := by
  intro a b
  simp only [map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact F.algebraMap_mem _
theorem inField_C_C (F : IntermediateField K L) (a : L) (ha : a ∈ F) :
    InField F (C (C a)) := by
  apply (inField_iff_lifts F _).mpr
  exact ⟨C (C ⟨a,ha⟩), by simp [map]⟩
theorem inField_X (F : IntermediateField K L) : InField F (X : L[X][X]) := by
  exact (inField_iff_lifts F _).mpr ⟨X, by simp [map]⟩
theorem inField_C_X (F : IntermediateField K L) : InField F (C (X : L[X])) := by
  exact (inField_iff_lifts F _).mpr ⟨C X, by simp [map]⟩
theorem eval_mem (F : IntermediateField K L) (P : L[X])
    (hP : ∀ a, P.coeff a ∈ F) (t : L) (ht : t ∈ F) : P.eval t ∈ F := by
  rw [Polynomial.eval_eq_sum_range]
  exact F.sum_mem fun a _ => F.mul_mem (hP a) (pow_mem ht a)
end Bivariate
namespace AdjugateAlgebra
open Polynomial Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem coordinates_mem {R ι : Type*} [AddCommGroup R] [Module L R]
    (F : IntermediateField K L) (f : L[X][X] →ₗ[L] R) (b : Basis ι L R)
    (hmon : ∀ a d i, b.repr (f (monomial a (monomial d 1))) i ∈ F)
    (P : L[X][X]) (hP : Bivariate.InField F P) (i : ι) :
    b.repr (f P) i ∈ F := by
  rw [eq_sum_bivariate P, map_sum, map_sum, finsetSum_apply]
  apply F.sum_mem
  intro a _
  rw [map_sum, map_sum, finsetSum_apply]
  apply F.sum_mem
  intro d _
  have he : monomial a (monomial d ((P.coeff a).coeff d)) =
      ((P.coeff a).coeff d) • monomial a (monomial d (1 : L)) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact F.mul_mem (hP a d) (hmon a d i)
variable {k : ℕ}
theorem scaled_coeff_mem (F : IntermediateField K L) (P : L[X][X])
    (hP : Bivariate.InField F P) (a d : ℕ) :
    ((scaleHom P).coeff a).coeff d ∈ F := by
  rw [coeff_scaleHom]
  split_ifs
  · exact hP _ _
  · exact F.zero_mem
omit [Algebra K L] in
theorem map_rowEntry (f : K →+* L) (θ : Fin (k+1) → K)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) K) (i : Fin (k+1)) :
    Bivariate.map f (rowEntry (pencilBase θ A) i) =
      rowEntry (pencilBase (fun j => f (θ j)) (A.map f)) i := by
  have hp : (pencilMatrix (pencilBase θ A)).map (Bivariate.map f) =
      pencilMatrix (pencilBase (fun j => f (θ j)) (A.map f)) := by
    apply Matrix.ext
    intro j l
    by_cases hjl : j=l <;> simp [pencilMatrix, pencilBase, Bivariate.map,
      hjl]
  have ha := (Bivariate.map f).map_adjugate (pencilMatrix (pencilBase θ A))
  change (pencilMatrix (pencilBase θ A)).adjugate.map (Bivariate.map f) =
    ((pencilMatrix (pencilBase θ A)).map (Bivariate.map f)).adjugate at ha
  rw [hp] at ha
  simp only [rowEntry, map_sum]
  apply sum_congr rfl
  intro j _
  exact congrFun (congrFun ha j) i
end AdjugateAlgebra
end

section
namespace AdjugateAlgebra
open Polynomial Matrix Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {k : ℕ}
theorem low_coefficients_mem (F : IntermediateField K L)
    (θ : Fin (k+1) → L) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) L) (hk : 0 < k)
    (P : L[X][X]) (hP : TotalDegreeLE P (k-1))
    (hcoord : ∀ i, (rowBasis θ hθ A hk).repr
      ((Ideal.Quotient.mkₐ L (rowIdeal (pencilBase θ A))) P) i ∈ F) :
    Bivariate.InField F P := by
  intro a b
  by_cases hab : a+b ≤ k-1
  · let i : PlaneIndex (k-1) := ⟨(⟨a,by omega⟩,⟨a+b+1,by omega⟩),by
      change a < a+b+1
      omega⟩
    have h := hcoord i
    rw [rowBasis_repr θ hθ A hk P hP] at h
    change (P.coeff a).coeff (a+b+1-a-1) ∈ F at h
    rwa [show a+b+1-a-1=b by omega] at h
  · rw [hP a b (by omega)]
    exact F.zero_mem
theorem rowEntry_inField (F : IntermediateField K L)
    (θ : Fin (k+1) → L) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) L) (hk : 0 < k)
    (hθF : ∀ i, θ i ∈ F)
    (hmon : ∀ a d i, (rowBasis θ hθ A hk).repr
      ((Ideal.Quotient.mkₐ L (rowIdeal (pencilBase θ A)))
        (monomial a (monomial d 1))) i ∈ F) (j : Fin (k+1)) :
    Bivariate.InField F (rowEntry (pencilBase θ A) j) := by
  let q := Ideal.Quotient.mkₐ L (rowIdeal (pencilBase θ A))
  let P := rowEntry (pencilBase θ A) j
  let P₀ := rowEntry (pencilBase θ 0) j
  have hP₀ : Bivariate.InField F P₀ := by
    apply (Bivariate.inField_iff_lifts F _).mpr
    refine ⟨rowEntry (pencilBase (fun i => (⟨θ i,hθF i⟩ : F)) 0) j,?_⟩
    rw [map_rowEntry]
    rfl
  have hdeg : TotalDegreeLE (P-P₀) (k-1) := by
    apply TotalDegreeLE.pred_of_top_zero hk
    · exact (totalDegreeLE_rowEntry θ A j).sub (totalDegreeLE_rowEntry θ 0 j)
    · simp only [P,P₀,map_sub,coeff_sub,rowEntry_top,sub_self]
  have hzero : q P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span ⟨j,rfl⟩)
  have hlow : Bivariate.InField F (P-P₀) := by
    apply low_coefficients_mem F θ hθ A hk _ hdeg
    intro i
    change (rowBasis θ hθ A hk).repr (q (P-P₀)) i ∈ F
    rw [map_sub,hzero,zero_sub,map_neg,Finsupp.neg_apply]
    exact F.neg_mem (coordinates_mem F q.toLinearMap (rowBasis θ hθ A hk) hmon P₀ hP₀ i)
  simpa only [sub_add_cancel] using hlow.add hP₀
theorem column_contraction (θ : Fin (k+1) → L)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) L) (j : Fin (k+1)) :
    rowContraction θ A (fun i => A i j) = (pencilMatrix (pencilBase θ A)).det -
      (X + C (X * C (θ j))) * rowEntry (pencilBase θ A) j := by
  classical
  let v : Fin (k+1) → L[X] := Pi.single j 1
  have hv : rowPair (pencilBase θ A) v = rowEntry (pencilBase θ A) j := by
    simp [v,rowPair_eq_sum,Pi.single_apply,apply_ite]
  have hc : (pencilBase θ A).mulVec v =
      (X * C (θ j)) • v + fun i => C (A i j) := by
    funext i
    by_cases hij : i=j
    · subst i
      simp [pencilBase,v,Matrix.mulVec_single]
    · simp [pencilBase,v,Matrix.mulVec_single,hij]
  have hh := X_mul_rowPair (pencilBase θ A) v
  rw [rowPair_neg,hc,rowPair_add,rowPair_smul,hv] at hh
  have hs : (∑ i, v i) = 1 := by simp [v,Pi.single_apply]
  rw [hs,map_one,one_mul] at hh
  change X * rowEntry (pencilBase θ A) j =
    -(C (X*C (θ j)) * rowEntry (pencilBase θ A) j +
      rowContraction θ A (fun i => A i j)) + _ at hh
  linear_combination hh
theorem determinant_mem_rowIdeal (θ : Fin (k+1) → L)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) L) :
    (pencilMatrix (pencilBase θ A)).det ∈ rowIdeal (pencilBase θ A) := by
  have h := column_contraction θ A 0
  have he : (pencilMatrix (pencilBase θ A)).det =
      rowContraction θ A (fun i => A i 0) +
      (X+C (X*C (θ 0))) * rowEntry (pencilBase θ A) 0 := by
    linear_combination -h
  rw [he]
  exact Ideal.add_mem _ (rowContraction_mem θ A _) (Ideal.mul_mem_left _ _ (subset_span ⟨0,rfl⟩))
end AdjugateAlgebra
namespace AdjugateAlgebra
open Polynomial Matrix Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {k : ℕ}
theorem slopeTrace_eval (θ v : Fin (k+1) → L) (i : Fin (k+1)) :
    (slopeTrace θ v).eval (-θ i) =
      v i * ∏ l ∈ univ.erase i, (-θ i + θ l) := by
  classical
  simp only [slopeTrace,spectralSlope,Matrix.adjugate_diagonal,
    trace,diag_apply,Matrix.mul_diagonal,Matrix.map_apply,Matrix.diagonal_apply_eq,
    eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X]
  apply sum_eq_single i
  · intro j _ hji
    have hp : ∏ l ∈ univ.erase j, (-θ i + θ l) = 0 := by
      apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hji,mem_univ i⟩)
      simp
    simp [hp]
  · simp
theorem matrix_inField_of_rows (F : IntermediateField K L)
    (θ : Fin (k+1) → L) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) L)
    (hθF : ∀ i, θ i ∈ F)
    (hdet : Bivariate.InField F (pencilMatrix (pencilBase θ A)).det)
    (hrow : ∀ j, Bivariate.InField F (rowEntry (pencilBase θ A) j)) :
    ∀ i j, A i j ∈ F := by
  classical
  intro i j
  have hlin : Bivariate.InField F (X + C (X * C (θ j))) := by
    rw [map_mul]
    exact (Bivariate.inField_X F).add
      ((Bivariate.inField_C_X F).mul (Bivariate.inField_C_C F _ (hθF j)))
  have hc : Bivariate.InField F (rowContraction θ A (fun l => A l j)) := by
    rw [column_contraction]
    exact hdet.sub (hlin.mul (hrow j))
  have hs : ∀ a, (slopeTrace θ (fun l => A l j)).coeff a ∈ F := by
    intro a
    rw [← rowContraction_top θ A]
    exact scaled_coeff_mem F _ hc k a
  have he := Bivariate.eval_mem F _ hs (-θ i) (F.neg_mem (hθF i))
  rw [slopeTrace_eval] at he
  have hp : (∏ l ∈ univ.erase i, (-θ i + θ l)) ∈ F := by
    exact F.prod_mem fun l _ => F.add_mem (F.neg_mem (hθF i)) (hθF l)
  have hn : (∏ l ∈ univ.erase i, (-θ i + θ l)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l hl hz
    have hei : θ l = θ i := by linear_combination hz
    exact (mem_erase.mp hl).1 (hθ hei)
  simpa only [mul_div_cancel_right₀ _ hn] using F.div_mem he hp
end AdjugateAlgebra
namespace Bivariate
open Module Polynomial
universe u
variable {K L R : Type u} [Field K] [Field L] [Algebra K L]
  [Infinite K] [IsAlgClosed L] [CommRing R] [Algebra L R] [Module.Finite L R]
theorem quotient_field_bound (p : K[X][X]) (hp : p ≠ 0)
    (q : L[X][X] →ₐ[L] R) (hq : Surjective q)
    (hpq : q (map (algebraMap K L) p) = 0)
    {n : ℕ} (b : Basis (Fin n) L R) (r s : Fin n → ℕ)
    (hb : ∀ i, b i = q (monomial (r i) (monomial (s i) 1))) :
    ∃ F : IntermediateField K L,
      trdeg K F ≤ (finrank L R : Cardinal) ∧
      ∀ a d i, b.repr (q (monomial a (monomial d 1))) i ∈ F := by
  let q' := q.comp (equivalence L).toAlgHom
  let p' := (equivalence K).symm p
  have hp' : p' ≠ 0 := fun h => hp ((equivalence K).symm.injective (h.trans (map_zero _).symm))
  have hq' : Surjective q' := hq.comp (equivalence L).surjective
  have hpq' : q' (MvPolynomial.map (algebraMap K L) p') = 0 := by
    change q (equivalence L (MvPolynomial.map (algebraMap K L) p')) = 0
    rw [equivalence_map, AlgEquiv.apply_symm_apply]
    exact hpq
  have hb' : ∀ i, b i = q' (MvPolynomial.X 0 ^ r i * MvPolynomial.X 1 ^ s i) := by
    intro i
    change b i = q (equivalence L _)
    rw [equivalence_monomial, hb]
  obtain ⟨F,hF,hA,hB,hv⟩ := CurveQuotientParameters.chart_field_bound p' hp' q' hq' hpq' b r s hb'
  refine ⟨F,hF,?_⟩
  intro a d i
  have h := FinitePlaneFrames.monomial_coordinates_mem F q' b hA hB hv a d i
  simpa only [q', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, equivalence_monomial] using h
end Bivariate
namespace DeterminantFibers
open Polynomial Module AdjugateAlgebra
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [Infinite K] [IsAlgClosed L] {k : ℕ}
theorem matrix_field_bound (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) L) (hk : 0 < k)
    (p : K[X][X]) (hp : p ≠ 0)
    (hdet : (pencilMatrix (pencilBase (fun i => algebraMap K L (θ i)) A)).det =
      Bivariate.map (algebraMap K L) p) :
    ∃ F : IntermediateField K L,
      trdeg K F ≤ ((k+1).choose 2 : Cardinal) ∧ ∀ i j, A i j ∈ F := by
  classical
  let θ' : Fin (k+1) → L := fun i => algebraMap K L (θ i)
  have hθ' : Injective θ' := (FaithfulSMul.algebraMap_injective K L).comp hθ
  let I := rowIdeal (pencilBase θ' A)
  let q := Ideal.Quotient.mkₐ L I
  have : Module.Finite L (L[X][X] ⧸ I) := finite_row_quotient θ' hθ' A hk
  let b := rowBasis θ' hθ' A hk
  let e := Fintype.equivFin (PlaneIndex (k-1))
  let b' := b.reindex e
  let r : Fin (card (PlaneIndex (k-1))) → ℕ := fun i => (e.symm i).val.1.val
  let s : Fin (card (PlaneIndex (k-1))) → ℕ :=
    fun i => (e.symm i).val.2.val-(e.symm i).val.1.val-1
  have hb' : ∀ i, b' i = q (monomial (r i) (monomial (s i) 1)) := by
    intro i
    exact (b.reindex_apply e i).trans (rowBasis_apply θ' hθ' A hk (e.symm i))
  have hpq : q (Bivariate.map (algebraMap K L) p) = 0 := by
    rw [← hdet]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (determinant_mem_rowIdeal θ' A)
  obtain ⟨F,hF,hmon⟩ := Bivariate.quotient_field_bound p hp q
    (Ideal.Quotient.mkₐ_surjective L I) hpq b' r s hb'
  have hmon' : ∀ a d i, b.repr (q (monomial a (monomial d 1))) i ∈ F := by
    intro a d i
    have h := hmon a d (e i)
    simpa only [b',Basis.repr_reindex_apply,Equiv.symm_apply_apply] using h
  refine ⟨F,?_,?_⟩
  · rw [row_quotient_finrank θ' hθ' A hk] at hF
    exact hF
  · apply matrix_inField_of_rows F θ' hθ' A
    · intro i
      exact F.algebraMap_mem (θ i)
    · rw [hdet]
      exact Bivariate.inField_map F p
    · exact rowEntry_inField F θ' hθ' A hk (fun i => F.algebraMap_mem (θ i)) hmon'
end DeterminantFibers
namespace AlgebraicDimension
open Order
variable {R S : Type*} [CommRing R] [CommRing S]
theorem krullDim_le_of_integral (f : R →+* S) (hf : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  let : Algebra R S := f.toAlgebra
  let : Algebra.IsIntegral R S := ⟨hf⟩
  apply krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro I J hIJ
  exact Ideal.IsIntegral.under_lt_under hIJ
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
end AlgebraicDimension
namespace AlgebraicDimension
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
theorem krullDim_le_of_field_images [FiniteType K A] (n : ℕ)
    (h : ∀ (L : Type u) [Field L] [Algebra K L] (f : A →ₐ[K] L),
      trdeg K f.range ≤ (n : Cardinal)) :
    ringKrullDim A ≤ n := by
  nontriviality A
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let R := MvPolynomial (Fin s) K
  let : Algebra R A := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral R A := ⟨hint⟩
  have hg' : (⊥ : Ideal A).comap (algebraMap R A) ≤ (⊥ : Ideal R) := by
    rw [← RingHom.ker_eq_comap_bot]
    exact le_of_eq ((RingHom.injective_iff_ker_eq_bot _).mp hg)
  obtain ⟨q, _, hq, hq0⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (⊥ : Ideal R) (⊥ : Ideal A) hg'
  let : q.IsPrime := hq
  let L := FractionRing (A ⧸ q)
  let f : A →ₐ[K] L := (toAlgHom K (A ⧸ q) L).comp (Ideal.Quotient.mkₐ K q)
  have hqgi : Injective ((Ideal.Quotient.mk q).comp g.toRingHom) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    change (⊥ : Ideal (A ⧸ q)).comap ((Ideal.Quotient.mk q).comp g.toRingHom) = ⊥
    rw [← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact hq0
  have hfg : Injective (f.comp g) :=
    (IsFractionRing.injective (A ⧸ q) L).comp hqgi
  have hrg : Injective (f.rangeRestrict.comp g) := by
    intro x y he
    exact hfg (congrArg Subtype.val he)
  have hs : s ≤ n := by
    have hc := (trdeg_le_of_injective (f.rangeRestrict.comp g) hrg).trans (h L f)
    simpa only [trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast,
      Nat.cast_le] using hc
  calc
    ringKrullDim A ≤ ringKrullDim R := krullDim_le_of_integral g.toRingHom hint
    _ = s := by simp [R]
    _ ≤ n := by exact_mod_cast hs
end AlgebraicDimension
end

section
namespace DeterminantFiberScheme
open Polynomial
universe u
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
def pencil (θ : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R[X][X] :=
  (X : R[X][X]) • 1 +
    (((X : R[X]) • (diagonal θ).map C + A.map C).map C)
theorem determinant_ne_zero [Nontrivial R] (θ : Fin n → R)
    (A : Matrix (Fin n) (Fin n) R) : (pencil θ A).det ≠ 0 := by
  have hc : (pencil θ A).det.coeff n = 1 := by
    have hm : (1 : Matrix (Fin n) (Fin n) R[X]).map C = 1 := C.mapMatrix.map_one
    simpa only [pencil, hm, card_fin, Matrix.det_one] using
      coeff_det_X_add_C_card (1 : Matrix (Fin n) (Fin n) R[X])
        ((X : R[X]) • (diagonal θ).map C + A.map C)
  intro hz
  rw [hz, coeff_zero] at hc
  exact zero_ne_one hc
variable (K : Type u) [Field K]
variable {K}
theorem range_le_of_variables_mem {σ : Type*} {L : Type u} [Field L] [Algebra K L]
    (f : MvPolynomial σ K →ₐ[K] L) (F : IntermediateField K L)
    (h : ∀ i, f (MvPolynomial.X i) ∈ F) : f.range ≤ F.toSubalgebra := by
  rintro y ⟨p, rfl⟩
  change f p ∈ F
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.algHom_C] using F.algebraMap_mem c
  | add p q hp hq => simpa only [map_add] using F.add_mem hp hq
  | mul_X p i hp => simpa only [map_mul] using F.mul_mem hp (h i)
end DeterminantFiberScheme
namespace DeterminantFibers
open Polynomial AdjugateAlgebra
universe u
variable {K L : Type u} [Field K] [Infinite K] [Field L] [Algebra K L]
  [IsAlgClosed L] {k : ℕ}
def curveCoefficientField (P : L[X][X]) : IntermediateField K L :=
  IntermediateField.adjoin K (range (fun ab : ℕ × ℕ => (P.coeff ab.1).coeff ab.2))
omit [Infinite K] [IsAlgClosed L] in
lemma coefficient_mem_curveCoefficientField (P : L[X][X]) (a b : ℕ) :
    (P.coeff a).coeff b ∈ curveCoefficientField (K := K) P :=
  IntermediateField.subset_adjoin K _ (mem_range_self (a,b))
theorem matrix_field_bound_over_curve (θ : Fin (k+1) → K)
    (hθ : Injective θ) (A : Matrix (Fin (k+1)) (Fin (k+1)) L)
    (hk : 0 < k) (B : ℕ)
    (hB : trdeg K (curveCoefficientField (K := K)
      (pencilMatrix (pencilBase (fun i => algebraMap K L (θ i)) A)).det) ≤ (B : Cardinal)) :
    ∃ F : IntermediateField K L,
      trdeg K F ≤ (B + (k+1).choose 2 : ℕ) ∧ ∀ i j, A i j ∈ F := by
  classical
  let P := (pencilMatrix (pencilBase (fun i => algebraMap K L (θ i)) A)).det
  let E := curveCoefficientField (K := K) P
  let : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨p,hp⟩ := (Bivariate.inField_iff_lifts E P).mp
    (coefficient_mem_curveCoefficientField P)
  have hp0 : p ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hp
    exact DeterminantFiberScheme.determinant_ne_zero _ _ hp.symm
  let θE : Fin (k+1) → E := fun i => algebraMap K E (θ i)
  have hθE : Injective θE := (algebraMap K E).injective.comp hθ
  have hdet : (pencilMatrix (pencilBase (fun i => algebraMap E L (θE i)) A)).det =
      Bivariate.map (algebraMap E L) p := by
    exact hp.symm
  obtain ⟨F,hF,hAF⟩ := matrix_field_bound θE hθE A hk p hp0 hdet
  let : IsScalarTower K E F := of_algebraMap_eq fun _ => rfl
  let : FaithfulSMul E F := (faithfulSMul_iff_algebraMap_injective E F).mpr
    (algebraMap E F).injective
  refine ⟨F.restrictScalars K, ?_, hAF⟩
  change trdeg K F ≤ _
  rw [← trdeg_add_eq K E]
  exact (add_le_add hB hF).trans_eq (by simp)
end DeterminantFibers
namespace SpectralDimension
open MvPolynomial Polynomial Matrix
open Conductor AdjugateAlgebra DeterminantFibers
universe u
def normalizationDefect {L : Type u} [Field L] {k : ℕ}
    (θ : Fin (k+1) → L) (A : Matrix (Fin (k+1)) (Fin (k+1)) L) : ℕ∞ :=
  let T := -(pencilBase θ A)
  let Q := FractionRing L[X]
  let R := integralClosure L[X] (AdjoinRoot (T.charpoly.map (algebraMap L[X] Q)))
  Module.length L (R ⧸ LinearMap.range
    (normalizationInclusion (Q := Q) T.charpoly T.charpoly_monic).toLinearMap)
variable (K : Type u) [Field K]
def gradientIdeal {k : ℕ} (θ : Fin (k+1) → K) (q : ℕ) :
    Ideal (MvPolynomial (Fin (k+1) × Fin (k+1)) K) :=
  span (range (fun ij => pderiv ij (Selector.diagonalCoefficient
    (Matrix.of fun a b => (MvPolynomial.X (a,b) :
      MvPolynomial (Fin (k+1) × Fin (k+1)) K)) (fun i => MvPolynomial.C (θ i)) q)))
variable {K}
theorem field_point_critical {L : Type u} [Field L] [Algebra K L] {k q : ℕ}
    (θ : Fin (k+1) → K)
    (f : (MvPolynomial (Fin (k+1) × Fin (k+1)) K ⧸ gradientIdeal K θ q) →ₐ[K] L) :
    let g := f.comp (Ideal.Quotient.mkₐ K (gradientIdeal K θ q))
    ∀ ij, MvPolynomial.eval (fun ab => g (MvPolynomial.X (ab.1,ab.2)))
      (pderiv ij (Selector.diagonalCoefficient
        (Matrix.of fun a b => (MvPolynomial.X (a,b) :
          MvPolynomial (Fin (k+1) × Fin (k+1)) L))
        (fun i => MvPolynomial.C (algebraMap K L (θ i))) q)) = 0 := by
  classical
  intro g ij
  let P := Selector.diagonalCoefficient
    (Matrix.of fun a b => (MvPolynomial.X (a,b) :
      MvPolynomial (Fin (k+1) × Fin (k+1)) K)) (fun i => MvPolynomial.C (θ i)) q
  have hP : MvPolynomial.map (algebraMap K L) P = Selector.diagonalCoefficient
      (Matrix.of fun a b => (MvPolynomial.X (a,b) :
        MvPolynomial (Fin (k+1) × Fin (k+1)) L))
      (fun i => MvPolynomial.C (algebraMap K L (θ i))) q := by
    dsimp [P]
    rw [Selector.diagonalCoefficient_map]
    simp only [Matrix.of_apply, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  rw [← hP, MvPolynomial.pderiv_map, MvPolynomial.eval_map]
  have hg : MvPolynomial.aeval (fun ab => g (MvPolynomial.X (ab.1,ab.2))) = g := by
    ext ab
    simp only [MvPolynomial.aeval_X, Prod.mk.eta]
  change MvPolynomial.aeval _ (pderiv ij P) = 0
  rw [hg]
  change f (Ideal.Quotient.mk _ (pderiv ij P)) = 0
  have hm : pderiv ij P ∈ gradientIdeal K θ q :=
    subset_span (mem_range_self ij)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
end SpectralDimension
end

section
namespace NormalizationMonogenic
open Polynomial
section Nilpotent
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
lemma adjoin_eq_top_of_nilpotent_reduction (u : A) (p : R[X])
    (hp : IsNilpotent (aeval u p))
    (h : ∀ z : A, ∃ q : R[X], ∃ w : A, z = aeval u q + aeval u p * w) :
    Algebra.adjoin R {u} = ⊤ := by
  have hd (n : ℕ) (z : A) :
      ∃ q : R[X], ∃ w : A, z = aeval u q + (aeval u p)^n*w := by
    induction n with
    | zero => exact ⟨0,z,by simp⟩
    | succ n ih =>
      obtain ⟨q,w,hw⟩ := ih
      obtain ⟨r,v,hv⟩ := h w
      refine ⟨q+p^n*r,v,?_⟩
      rw [hw,hv]
      simp only [map_add,map_mul,map_pow,pow_succ]
      ring
  rcases hp with ⟨n,hn⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
  intro z
  obtain ⟨q,w,hw⟩ := hd n z
  exact ⟨q,by simpa [hn] using hw.symm⟩
end Nilpotent
section Nakayama
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
lemma nilradical_eq_span_of_mod_square
    (ρ v a : A) (hρ : span {ρ} = nilradical A)
    (ha : a ∈ nilradical A) (hr : ρ - v*a ∈ (nilradical A)^2) :
    nilradical A = span {a} := by
  apply le_antisymm
  · apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian (nilradical A)) Ideal.radical_le_jacobson
    nth_rw 1 [← hρ]
    rw [span_le]
    intro z hz
    have heq : z = ρ := mem_singleton_iff.mp hz
    subst z
    change ρ ∈ span {a} ⊔ nilradical A • nilradical A
    have hr' : ρ - v*a ∈ span {a} ⊔ nilradical A • nilradical A := by
      apply Submodule.mem_sup_right
      simpa only [Ideal.smul_eq_mul, pow_two] using hr
    have hvp : v*a ∈ span {a} ⊔ nilradical A • nilradical A :=
      Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (subset_span (by simp)))
    simpa using (span {a} ⊔ nilradical A • nilradical A).add_mem hr' hvp
  · exact span_le.mpr (by simpa using ha)
end Nakayama
section Global
variable {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A]
  [Algebra K A] [Module.Finite K A] [IsPrincipalIdealRing A]
lemma exists_adjoin_eq_top : ∃ u : A, Algebra.adjoin K {u} = ⊤ := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : IsNoetherianRing A := IsNoetherianRing.of_finite K A
  let J := nilradical A
  let ρ := Submodule.IsPrincipal.generator J
  have hJρ : span {ρ} = J := Submodule.IsPrincipal.span_singleton_generator J
  have hρ : ρ ∈ J := by rw [← hJρ]; exact subset_span (by simp)
  let ι := MaximalSpectrum A
  let : Fintype ι := Fintype.ofFinite _
  let θ : ι → K := fun i => Infinite.natEmbedding K ((Fintype.equivFin ι) i).val
  have hθ : Injective θ := (Infinite.natEmbedding K).injective.comp
    (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  have hcop : Pairwise (fun i j : ι => IsCoprime (i.asIdeal ^ 2) (j.asIdeal ^ 2)) :=
    fun i j hij => (i.isCoprime_of_ne hij).pow
  obtain ⟨u,hu⟩ := Ideal.pi_quotient_surjective hcop
    (fun i => Ideal.Quotient.mk (i.asIdeal ^ 2) (algebraMap K A (θ i) + ρ))
  let p : K[X] := ∏ i : ι, (X - C (θ i))
  have hp0 (i : ι) : p.eval (θ i) = 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have hp' (i : ι) : p.derivative.eval (θ i) ≠ 0 := by
    simpa only [eval₂_id] using
      (separable_prod_X_sub_C_iff.mpr hθ).eval₂_derivative_ne_zero
        (RingHom.id K) (by simpa only [eval₂_id] using hp0 i)
  have hρi (i : ι) : ρ ∈ i.asIdeal := by
    exact nilradical_le_prime i.asIdeal hρ
  have hut (i : ι) : Ideal.Quotient.mk i.asIdeal u =
      algebraMap K (A ⧸ i.asIdeal) (θ i) := by
    have h := congrArg (Ideal.Quotient.factor (Ideal.pow_le_self (by decide : 2 ≠ 0))) (hu i)
    change Ideal.Quotient.mk i.asIdeal u = Ideal.Quotient.mk i.asIdeal
      (algebraMap K A (θ i) + ρ) at h
    simpa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hρi i)] using h
  have hpu (i : ι) : Ideal.Quotient.mk (i.asIdeal ^ 2) (aeval u p) =
      algebraMap K (A ⧸ i.asIdeal ^ 2) (p.derivative.eval (θ i)) *
        Ideal.Quotient.mk (i.asIdeal ^ 2) ρ := by
    have hn : (Ideal.Quotient.mk (i.asIdeal ^ 2) ρ)^2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (hρi i) 2
    change (Ideal.Quotient.mkₐ K (i.asIdeal ^ 2)) (aeval u p) = _
    rw [← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, hu i, map_add]
    change aeval (algebraMap K _ (θ i) + Ideal.Quotient.mk (i.asIdeal^2) ρ) p = _
    rw [aeval_add_of_sq_eq_zero _ _ _ hn]
    simp only [aeval_algebraMap_apply_eq_algebraMap_eval, hp0, map_zero, zero_add]
  obtain ⟨v,hv⟩ := Ideal.pi_quotient_surjective hcop
    (fun i => algebraMap K (A ⧸ i.asIdeal^2) ((p.derivative.eval (θ i))⁻¹))
  have hr : ρ - v * aeval u p ∈ J^2 := by
    rw [show J^2 = ⨅ i : ι, i.asIdeal^2 from IsArtinianRing.nilradical_pow_eq_iInf A 2]
    simp only [Ideal.mem_iInf]
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hv i, hpu,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hp' i), map_one, one_mul, sub_self]
  have hpJ : aeval u p ∈ J := by
    rw [show J = ⨅ i : ι, i.asIdeal from IsArtinianRing.nilradical_eq_iInf A]
    simp only [Ideal.mem_iInf]
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mkₐ K i.asIdeal) (aeval u p) = 0
    rw [← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, hut,
      aeval_algebraMap_apply_eq_algebraMap_eval, hp0, map_zero]
  have hJp : J = span {aeval u p} :=
    nilradical_eq_span_of_mod_square ρ v (aeval u p) hJρ hpJ hr
  refine ⟨u, adjoin_eq_top_of_nilpotent_reduction u p ?_ ?_⟩
  · exact mem_nilradical.mp hpJ
  · intro z
    let (i : ι) : Field (A ⧸ i.asIdeal) := Ideal.Quotient.field _
    choose c hc using fun i : ι =>
      (IsAlgClosed.algebraMap_bijective_of_isIntegral
        (k := K) (K := A ⧸ i.asIdeal)).2 (Ideal.Quotient.mk i.asIdeal z)
    let q := Lagrange.interpolate univ θ c
    have hq (i : ι) : q.eval (θ i) = c i :=
      Lagrange.eval_interpolate_at_node _ hθ.injOn (mem_univ i)
    have hz : z - aeval u q ∈ J := by
      rw [show J = ⨅ i : ι, i.asIdeal from IsArtinianRing.nilradical_eq_iInf A]
      simp only [Ideal.mem_iInf]
      intro i
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      change _ = (Ideal.Quotient.mkₐ K i.asIdeal) (aeval u q)
      rw [← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, hut,
        aeval_algebraMap_apply_eq_algebraMap_eval, hq, hc]
    rw [hJp,mem_span_singleton] at hz
    obtain ⟨w,hw⟩ := hz
    exact ⟨q,w,by linear_combination hw⟩
end Global
end NormalizationMonogenic
namespace NormalizationMonogenic
open Polynomial
section LocalLift
variable {S B : Type*} [CommRing S] [IsLocalRing S] [CommRing B]
  [Algebra S B] [Module.Finite S B]
lemma adjoin_eq_top_of_residue_surjective (u : B)
    (hu : Surjective fun p : S[X] =>
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal S).map (algebraMap S B)) (aeval u p)) :
    Algebra.adjoin S {u} = ⊤ := by
  let A := Algebra.adjoin S {u}
  have him : (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal S).map (algebraMap S B))) ''
      (A : Set B) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨p,hp⟩ := hu z
    refine ⟨aeval u p, ?_, hp⟩
    change aeval u p ∈ Algebra.adjoin S {u}
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p,rfl⟩
  have hspan := (IsLocalRing.quotient_span_eq_top_iff_span_eq_top (S := B) (A : Set B)).mp
    (by rw [him]; exact Submodule.span_univ)
  apply Subalgebra.toSubmodule_injective
  change A.toSubmodule = ⊤
  change Submodule.span S (A.toSubmodule : Set B) = ⊤ at hspan
  simpa only [Submodule.span_eq] using hspan
lemma exists_adjoin_eq_top_of_residue_principal
    [IsAlgClosed (IsLocalRing.ResidueField S)]
    [IsPrincipalIdealRing (B ⧸ (IsLocalRing.maximalIdeal S).map (algebraMap S B))] :
    ∃ u : B, Algebra.adjoin S {u} = ⊤ := by
  let J := (IsLocalRing.maximalIdeal S).map (algebraMap S B)
  let Q := B ⧸ J
  let K := IsLocalRing.ResidueField S
  let : Algebra K Q := Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
  have : IsScalarTower S K Q := of_algebraMap_eq fun x => rfl
  have : Module.Finite K Q := Module.Finite.of_restrictScalars_finite S K Q
  obtain ⟨v,hv⟩ := exists_adjoin_eq_top (K := K) (A := Q)
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨u, adjoin_eq_top_of_residue_surjective u ?_⟩
  intro z
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hv
  obtain ⟨p,hp⟩ := hv z
  obtain ⟨p',hp'⟩ := Polynomial.map_surjective (IsLocalRing.residue S)
    Ideal.Quotient.mk_surjective p
  refine ⟨p', ?_⟩
  change (Ideal.Quotient.mkₐ S J) (aeval u p') = z
  rw [← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, hu]
  rw [← hp, ← hp']
  exact (aeval_map_algebraMap K v p').symm
lemma exists_adjoin_eq_top_of_principal [IsPrincipalIdealRing B]
    [IsAlgClosed (IsLocalRing.ResidueField S)] :
    ∃ u : B, Algebra.adjoin S {u} = ⊤ := by
  have : IsPrincipalIdealRing (B ⧸ (IsLocalRing.maximalIdeal S).map (algebraMap S B)) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact exists_adjoin_eq_top_of_residue_principal
end LocalLift
end NormalizationMonogenic
namespace NormalizationDerivation
open Polynomial TensorProduct
section Localization
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  [Algebra.FormallyEtale S T]
def extendEtale (d : Derivation R S S) : Derivation R T T :=
  ((TensorProduct.AlgebraTensorModule.rid S T T).toLinearMap.comp
    ((d.liftKaehlerDifferential.baseChange T).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap)).compDer
        (KaehlerDifferential.D R T)
@[simp] lemma extendEtale_algebraMap (d : Derivation R S S) (s : S) :
    extendEtale (T := T) d (algebraMap S T s) = algebraMap S T (d s) := by
  simp only [extendEtale, Derivation.coe_comp, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Derivation.coeFn_coe,
    LinearEquiv.coe_coe, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.baseChange_tmul, Derivation.liftKaehlerDifferential_comp_D,
    TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
end Localization
section Polynomial
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
def coeffDeriv (d : Derivation R S S) : Derivation R S[X] S[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
@[simp] lemma coeffDeriv_coeff (d : Derivation R S S) (p : S[X]) (i : ℕ) :
    (coeffDeriv d p).coeff i = d (p.coeff i) := rfl

@[simp] lemma coeffDeriv_C (d : Derivation R S S) (s : S) :
    coeffDeriv d (C s) = C (d s) := by
  ext i
  simp only [coeffDeriv_coeff, coeff_C]
  split_ifs <;> simp
def hamiltonian (d : Derivation R S S) (p : S[X]) :
    Derivation R S[X] S[X] :=
  p.derivative • coeffDeriv d - (coeffDeriv d p) • (derivative'.restrictScalars R)
lemma hamiltonian_self (d : Derivation R S S) (p : S[X]) : hamiltonian d p p = 0 := by
  simp only [hamiltonian, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul]
  ring
@[simp] lemma hamiltonian_C (d : Derivation R S S) (p : S[X]) (s : S) :
    hamiltonian d p (C s) = p.derivative * C (d s) := by
  simp [hamiltonian]
lemma hamiltonian_preserves_equation (d : Derivation R S S) (p q : S[X])
    (hq : p ∣ q) : p ∣ hamiltonian d p q := by
  obtain ⟨q,rfl⟩ := hq
  rw [Derivation.leibniz, hamiltonian_self]
  simp only [smul_eq_mul, mul_zero, add_zero]
  exact dvd_mul_right _ _
end Polynomial
section Monogenic
variable {R S B : Type*} [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
def scaledExtension (d : Derivation R S S) (u : B) (p : S[X])
    (hu : Algebra.adjoin S {u} = ⊤)
    (hp : ∀ q : S[X], aeval u q = 0 ↔ p ∣ q) : Derivation R B B :=
  Derivation.liftOfSurjective
    (f := (aeval u).restrictScalars R)
    (by change Surjective (aeval u : S[X] →ₐ[S] B)
        rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval])
    (d := hamiltonian d p)
    (fun q hq => (hp _).mpr (hamiltonian_preserves_equation d p q ((hp q).mp hq)))
lemma scaledExtension_aeval (d : Derivation R S S) (u : B) (p q : S[X])
    (hu : Algebra.adjoin S {u} = ⊤)
    (hp : ∀ q : S[X], aeval u q = 0 ↔ p ∣ q) :
    scaledExtension d u p hu hp (aeval u q) = aeval u (hamiltonian d p q) :=
  by
    unfold scaledExtension
    apply Derivation.liftOfSurjective_apply
@[simp] lemma scaledExtension_algebraMap (d : Derivation R S S) (u : B) (p : S[X])
    (hu : Algebra.adjoin S {u} = ⊤)
    (hp : ∀ q : S[X], aeval u q = 0 ↔ p ∣ q) (s : S) :
    scaledExtension d u p hu hp (algebraMap S B s) =
      aeval u p.derivative * algebraMap S B (d s) := by
  rw [← aeval_C u s, scaledExtension_aeval, hamiltonian_C, map_mul, aeval_C]
end Monogenic
end NormalizationDerivation
namespace NormalizationDerivation
open Polynomial
section FractionGenerator
variable {S Q L B : Type*} [CommRing S] [IsDomain S] [Field Q] [Field L] [CommRing B]
  [Algebra S Q] [IsFractionRing S Q] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [Algebra S B] [Algebra B L] [IsScalarTower S B L] [IsIntegralClosure B S L]
  [IsAlgebraic Q L]
lemma adjoin_fraction_generator {u : B} (hu : Algebra.adjoin S {u} = ⊤) :
    Algebra.adjoin Q {algebraMap B L u} = ⊤ := by
  have := IsIntegralClosure.isLocalization S Q L B
  let A := Algebra.adjoin Q {algebraMap B L u}
  have hb (b : B) : algebraMap B L b ∈ A := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hu
    obtain ⟨p,rfl⟩ := hu b
    change (toAlgHom S B L) (aeval u p) ∈ A
    rw [← aeval_algHom_apply]
    rw [← aeval_map_algebraMap Q]
    change aeval (algebraMap B L u) _ ∈ Algebra.adjoin Q {algebraMap B L u}
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨_,rfl⟩
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨⟨b,a⟩,he⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B (nonZeroDivisors S)) z
  obtain ⟨s,hs,ha⟩ := a.property
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have he' : z * algebraMap S L s = algebraMap B L b := by
    rw [algebraMap_apply S B L, ha]
    exact he
  have hq0 : algebraMap S Q s ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective S Q).ne hs0
  have hz : z = algebraMap Q L ((algebraMap S Q s)⁻¹) * algebraMap B L b := by
    rw [← he', algebraMap_apply S Q L]
    rw [mul_comm z, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul]
  rw [hz]
  exact A.mul_mem (A.algebraMap_mem _) (hb b)
end FractionGenerator
section Normalization
variable {R S Q L B : Type*} [CommRing R] [CommRing S] [IsDomain S]
  [IsIntegrallyClosed S] [IsLocalRing S] [IsAlgClosed (IsLocalRing.ResidueField S)]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Field L] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [FiniteDimensional Q L] [IsSeparable Q L]
  [CommRing B] [IsDedekindDomain B] [IsPrincipalIdealRing B]
  [Algebra S B] [Module.Finite S B] [Algebra B L] [IsScalarTower S B L]
  [IsIntegralClosure B S L] [IsTorsionFree S B]
  [Algebra R S] [Algebra R B] [IsScalarTower R S B]
include Q L in
lemma exists_scaled_normalization_derivation (d : Derivation R S S) :
    ∃ (g : B) (D : Derivation R B B),
      differentIdeal S B = span {g} ∧
      ∀ s : S, D (algebraMap S B s) = g * algebraMap S B (d s) := by
  obtain ⟨u,hu⟩ := NormalizationMonogenic.exists_adjoin_eq_top_of_principal (S := S) (B := B)
  have hi : IsIntegral S u := IsIntegralClosure.isIntegral S L u
  let p := minpoly S u
  have hp (q : S[X]) : aeval u q = 0 ↔ p ∣ q := minpoly.isIntegrallyClosed_dvd_iff hi q
  refine ⟨aeval u p.derivative, scaledExtension d u p hu hp, ?_, ?_⟩
  · have h := conductor_mul_differentIdeal S Q L u (adjoin_fraction_generator (Q := Q) hu)
    rw [conductor_eq_top_of_adjoin_eq_top hu, Ideal.top_mul] at h
    exact h
  · exact scaledExtension_algebraMap d u p hu hp
end Normalization
end NormalizationDerivation
end

section
namespace FrobeniusDVR
open IsDiscreteValuationRing
variable {K B : Type*} [CommRing K] [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra K B]
lemma valuation_le_derivation_add_one (D : Derivation K B B) (z : B) :
    (addVal B) z ≤ (addVal B) (D z) + 1 := by
  obtain ⟨π,hπ⟩ := exists_irreducible B
  by_cases hz : z = 0
  · simp [hz, map_zero]
  obtain ⟨n,hn⟩ := associated_pow_irreducible hz hπ
  obtain ⟨u,hu⟩ := hn.symm
  rw [← hu]
  cases n with
  | zero => simp [pow_zero, addVal_eq_zero_of_unit]
  | succ n =>
    have hdiv : π^(n+1) ∣ π * D (π^(n+1) * ↑u) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
      refine ⟨(n+1 : B) * D π * ↑u + π * D ↑u, ?_⟩
      rw [pow_succ]
      push_cast
      ring
    have hv := (addVal_le_iff_dvd (R := B)).mpr hdiv
    rw [hπ.addVal_pow, addVal_mul, addVal_uniformizer hπ] at hv
    simpa only [addVal_mul, hπ.addVal_pow, addVal_eq_zero_of_unit, add_zero,
      (add_comm (1 : ℕ∞) _)] using hv
variable [CharP B 2]
omit [IsDomain B] [IsDiscreteValuationRing B] in
lemma derivation_square (D : Derivation K B B) (a : B) : D (a^2) = 0 := by
  have htwo : (2 : B) = 0 := CharP.cast_eq_zero _ 2
  simp [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, htwo]
omit [IsDomain B] [IsDiscreteValuationRing B] in
lemma derivation_square_plus (D : Derivation K B B) (x c d : B) :
    D (c^2+x*d^2) = D x * d^2 := by
  rw [map_add, derivation_square, Derivation.leibniz, derivation_square]
  simp only [smul_eq_mul, mul_zero, zero_add]
  exact mul_comm _ _
lemma valuation_square_plus_le (D : Derivation K B B) (x c d : B) :
    (addVal B) (c^2+x*d^2) ≤ (addVal B) (D x) + 2*(addVal B) d + 1 := by
  have h := valuation_le_derivation_add_one D (c^2+x*d^2)
  simpa only [derivation_square_plus, addVal_mul, addVal_pow,
    nsmul_eq_mul, Nat.cast_ofNat] using h
omit [IsDomain B] [IsDiscreteValuationRing B] in
lemma branch_chain (D : Derivation K B B) (x y a b c d : B)
    (h : a^2+x*b^2+y*c^2+x*y*d^2 = 0) :
    (b^2+y*d^2) * D x + (c^2+x*d^2)*D y = 0 := by
  have hh := congrArg D h
  simp only [map_add, Derivation.leibniz, derivation_square, map_zero, zero_add] at hh
  convert hh using 1
  simp only [smul_eq_mul]
  ring
end FrobeniusDVR
namespace FrobeniusDVR
open IsDiscreteValuationRing
variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
lemma mem_ideal_of_valuation_product {I : Ideal B} {g f z : B}
    (hg : g ≠ 0) (h : I * span {g} = span {f})
    (hv : addVal B f ≤ addVal B g + addVal B z) : z ∈ I := by
  have hm : z*g ∈ I * span {g} := by
    rw [h, mem_span_singleton]
    apply (addVal_le_iff_dvd (R := B)).mp
    simpa only [addVal_mul, add_comm (addVal B z)] using hv
  obtain ⟨v,hv,he⟩ := Ideal.mem_mul_span_singleton.mp hm
  have he' : v = z := mul_right_cancel₀ hg he
  rwa [he'] at hv
end FrobeniusDVR
namespace FrobeniusDVR
open IsDiscreteValuationRing
variable {K B : Type*} [CommRing K] [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra K B] [CharP B 2]
lemma gradient_valuation (D : Derivation K B B) (x y a b c d : B)
    (h : a^2+x*b^2+y*c^2+x*y*d^2 = 0) :
    (addVal B) (c^2+x*d^2) ≤ (addVal B) (D x) + (addVal B) (b^2+y*d^2) := by
  by_cases hdy : D y = 0
  · have hh := branch_chain D x y a b c d h
    rw [hdy,mul_zero,add_zero] at hh
    rcases mul_eq_zero.mp hh with hf|hx
    · simp [hf]
    · simp [hx]
  · have he := congrArg (addVal B) (CharTwo.add_eq_zero.mp (branch_chain D x y a b c d h))
    rw [addVal_mul,addVal_mul] at he
    calc
      (addVal B) (c^2+x*d^2) ≤ (addVal B) (c^2+x*d^2) + (addVal B) (D y) := le_add_of_nonneg_right zero_le
      _ = (addVal B) (D x)+(addVal B) (b^2+y*d^2) := by rw [← he,add_comm]
lemma radical_gradient_valuation (D : Derivation K B B) (x y a b c d z : B)
    (h : a^2+x*b^2+y*c^2+x*y*d^2 = 0)
    (hz : z ∈ (span {b^2+y*d^2,c^2+x*d^2}).radical) :
    (addVal B) (c^2+x*d^2) ≤ (addVal B) (D x) + (addVal B) (d^2*z) := by
  by_cases hz1 : 1 ≤ (addVal B) z
  · have hh := valuation_square_plus_le D x c d
    rw [addVal_mul,addVal_pow,nsmul_eq_mul]
    calc
      (addVal B) (c^2+x*d^2) ≤ (addVal B) (D x)+2*(addVal B) d+1 := hh
      _ ≤ (addVal B) (D x)+2*(addVal B) d+(addVal B) z := add_le_add le_rfl hz1
      _ = (addVal B) (D x)+(2*(addVal B) d+(addVal B) z) := by ac_rfl
  · have hz0 : (addVal B) z = 0 := by
      have hh := lt_of_not_ge hz1
      exact le_antisymm (Order.le_of_lt_add_one hh) zero_le
    have hzu : IsUnit z := (addVal_eq_zero_iff (R := B)).mp hz0
    have hI : span {b^2+y*d^2,c^2+x*d^2} = ⊤ := by
      obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hz
      exact (span {b^2+y*d^2,c^2+x*d^2}).eq_top_of_isUnit_mem hn (hzu.pow n)
    have hu : IsUnit (b^2+y*d^2) ∨ IsUnit (c^2+x*d^2) := by
      by_contra! hh
      have hm : span {b^2+y*d^2,c^2+x*d^2} ≤ IsLocalRing.maximalIdeal B := by
        apply span_le.mpr
        intro w hw
        simp only [mem_insert_iff,mem_singleton_iff] at hw
        rcases hw with rfl|rfl
        · exact hh.1
        · exact hh.2
      rw [hI] at hm
      exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top (top_le_iff.mp hm)
    rcases hu with hfx|hfy
    · have hh := gradient_valuation D x y a b c d h
      rw [(addVal_eq_zero_iff (R := B)).mpr hfx,add_zero] at hh
      exact hh.trans (le_add_of_nonneg_right zero_le)
    · rw [(addVal_eq_zero_iff (R := B)).mpr hfy]
      exact zero_le
theorem radical_gradient_conductor (D : Derivation K B B)
    (x y a b c d g : B) (C : Ideal B)
    (hx : D x = g) (hg : g ≠ 0)
    (hC : C * span {g} = span {c^2+x*d^2})
    (h : a^2+x*b^2+y*c^2+x*y*d^2 = 0) :
    b^2+y*d^2 ∈ C ∧ c^2+x*d^2 ∈ C ∧
      ∀ z ∈ (span {b^2+y*d^2,c^2+x*d^2}).radical, d^2*z ∈ C := by
  refine ⟨?_,?_,?_⟩
  · apply mem_ideal_of_valuation_product hg hC
    simpa only [hx] using gradient_valuation D x y a b c d h
  · apply mem_ideal_of_valuation_product hg hC
    exact le_add_of_nonneg_left zero_le
  · intro z hz
    apply mem_ideal_of_valuation_product hg hC
    simpa only [hx] using radical_gradient_valuation D x y a b c d z h hz
end FrobeniusDVR
namespace FrobeniusDVR
open IsDiscreteValuationRing
variable {K B : Type*} [CommRing K] [CommRing B] [IsDedekindDomain B]
  [Algebra K B] [CharP B 2]
theorem radical_gradient_conductor_dedekind (D : Derivation K B B)
    (x y a b c d g : B) (C : Ideal B)
    (hx : D x = g) (hg : g ≠ 0) (hC0 : C ≠ ⊥)
    (hC : C * span {g} = span {c^2+x*d^2})
    (h : a^2+x*b^2+y*c^2+x*y*d^2 = 0) :
    b^2+y*d^2 ∈ C ∧ c^2+x*d^2 ∈ C ∧
      ∀ z ∈ (span {b^2+y*d^2,c^2+x*d^2}).radical, d^2*z ∈ C := by
  have hloc (P : Ideal B) [P.IsMaximal] (hP : P ≠ ⊥) :
      let φ := algebraMap B (Localization.AtPrime P)
      φ (b^2+y*d^2) ∈ C.map φ ∧ φ (c^2+x*d^2) ∈ C.map φ ∧
        ∀ z ∈ (span {b^2+y*d^2,c^2+x*d^2}).radical,
          φ (d^2*z) ∈ C.map φ := by
    let T := Localization.AtPrime P
    let φ := algebraMap B T
    have : IsDiscreteValuationRing T :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP T
    have hinj : Injective φ := IsLocalization.injective T P.primeCompl_le_nonZeroDivisors
    have : CharP T 2 := charP_of_injective_algebraMap hinj 2
    let D' := NormalizationDerivation.extendEtale (T := T) D
    have hx' : D' (φ x) = φ g := by
      simp only [D',φ,NormalizationDerivation.extendEtale_algebraMap,hx]
    have hC' : C.map φ * span {φ g} = span {(φ c)^2+φ x*(φ d)^2} := by
      have hh := congrArg (Ideal.map φ) hC
      rw [Ideal.map_mul φ C (span {g})] at hh
      simpa only [map_span,image_singleton,map_add,map_mul,map_pow] using hh
    have h' : (φ a)^2+φ x*(φ b)^2+φ y*(φ c)^2+φ x*φ y*(φ d)^2 = 0 := by
      simpa only [map_add,map_mul,map_pow,map_zero] using congrArg φ h
    obtain ⟨hfx,hfy,hz⟩ := radical_gradient_conductor D' (φ x) (φ y)
      (φ a) (φ b) (φ c) (φ d) (φ g) (C.map φ) hx' (by simpa only [map_zero] using hinj.ne hg) hC' h'
    refine ⟨by simpa only [map_add,map_mul,map_pow] using hfx,
      by simpa only [map_add,map_mul,map_pow] using hfy,?_⟩
    intro z hzm
    have hz' : φ z ∈ (span {(φ b)^2+φ y*(φ d)^2,
        (φ c)^2+φ x*(φ d)^2}).radical := by
      have hh := Ideal.map_radical_le φ (Ideal.mem_map_of_mem φ hzm)
      simpa only [map_span,image_insert_eq,image_singleton,
        map_add,map_mul,map_pow] using hh
    simpa only [map_mul,map_pow] using hz (φ z) hz'
  have hmem (z : B)
      (hz : ∀ (P : Ideal B) [P.IsMaximal], P ≠ ⊥ →
        algebraMap B (Localization.AtPrime P) z ∈
          C.map (algebraMap B (Localization.AtPrime P))) : z ∈ C := by
    apply Ideal.mem_of_localization_maximal
    intro P hP
    by_cases hP0 : P = ⊥
    · have hCt : C = ⊤ := by
        by_contra hCt
        exact hC0 ((hP.eq_of_le hCt (hP0 ▸ bot_le)).symm.trans hP0)
      exact Ideal.mem_map_of_mem _ (hCt ▸ Submodule.mem_top)
    · exact hz P hP0
  refine ⟨hmem _ (fun P _ hP => (hloc P hP).1),
    hmem _ (fun P _ hP => (hloc P hP).2.1),?_⟩
  intro z hz
  exact hmem _ (fun P _ hP => (hloc P hP).2.2 z hz)
end FrobeniusDVR
namespace ReducedBranchConductor
open Polynomial
section Branch
variable {K S Q L B : Type*} [CommRing K] [CommRing S] [IsDomain S]
  [IsIntegrallyClosed S] [IsLocalRing S] [IsAlgClosed (IsLocalRing.ResidueField S)]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Field L] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [FiniteDimensional Q L] [IsSeparable Q L]
  [CommRing B] [IsDedekindDomain B] [IsPrincipalIdealRing B]
  [Algebra S B] [Module.Finite S B] [Algebra B L] [IsScalarTower S B L]
  [IsIntegralClosure B S L] [IsTorsionFree S B]
  [Algebra K S] [Algebra K B] [IsScalarTower K S B] [CharP B 2]
include Q L in
theorem branch_conductor (δ : Derivation K S S) (x : S) (hx : δ x = 1)
    (y a b c d : B) (f w : S[X])
    (hygen : Algebra.adjoin Q {algebraMap B L y} = ⊤)
    (hfactor : f = minpoly S y * w)
    (hsep : (f.map (algebraMap S Q)).Separable)
    (hfy : aeval y f.derivative = c^2+algebraMap S B x*d^2)
    (h : a^2+algebraMap S B x*b^2+y*c^2+algebraMap S B x*y*d^2=0) :
    let J := conductor S y * span {aeval y w}
    b^2+y*d^2 ∈ J ∧ c^2+algebraMap S B x*d^2 ∈ J ∧
      ∀ z ∈ (span {b^2+y*d^2,c^2+algebraMap S B x*d^2}).radical,
        d^2*z ∈ J := by
  have hyf : aeval y f = 0 := by
    rw [hfactor,map_mul,minpoly.aeval,zero_mul]
  have hder0 : aeval y f.derivative ≠ 0 := by
    have hz : aeval (algebraMap B L y) (f.map (algebraMap S Q)) = 0 := by
      rw [aeval_map_algebraMap]
      change aeval ((toAlgHom S B L) y) f = 0
      rw [aeval_algHom_apply,hyf,map_zero]
    have hh := hsep.aeval_derivative_ne_zero hz
    intro he
    apply hh
    rw [derivative_map,aeval_map_algebraMap]
    change aeval ((toAlgHom S B L) y) f.derivative = 0
    rw [aeval_algHom_apply,he,map_zero]
  obtain ⟨g,D,hgD,hD⟩ :=
    NormalizationDerivation.exists_scaled_normalization_derivation (Q := Q) (L := L) (B := B) δ
  have hd : conductor S y * span {g} = span {aeval y (minpoly S y).derivative} := by
    rw [← hgD]
    exact conductor_mul_differentIdeal S Q L y hygen
  have hJ : (conductor S y * span {aeval y w}) * span {g} =
      span {c^2+algebraMap S B x*d^2} := by
    rw [mul_right_comm,hd,Ideal.span_singleton_mul_span_singleton,← map_mul]
    rw [← hfy]
    congr 1
    simp only [hfactor,derivative_mul,map_add,map_mul,minpoly.aeval,zero_mul,add_zero]
  have hg : g ≠ 0 := by
    intro hg
    rw [hg,Ideal.span_singleton_zero,Ideal.mul_bot] at hJ
    have hz : c^2+algebraMap S B x*d^2=0 := Ideal.span_singleton_eq_bot.mp hJ.symm
    exact hder0 (hfy.trans hz)
  have hJ0 : conductor S y * span {aeval y w} ≠ ⊥ := by
    intro hJ0
    rw [hJ0,Ideal.bot_mul] at hJ
    exact hder0 (hfy.trans (Ideal.span_singleton_eq_bot.mp hJ.symm))
  apply FrobeniusDVR.radical_gradient_conductor_dedekind D
    (algebraMap S B x) y a b c d g _ _ hg hJ0 hJ h
  rw [hD,hx,map_one,mul_one]
end Branch
end ReducedBranchConductor
end

section
namespace ReducedBranchConductor
open Polynomial
section Ideal
variable {S : Type*} [CommRing S]
def gradientIdeal (f b c d : S[X]) (x : S) : Ideal S[X] :=
  span {f, b^2+X*d^2,c^2+C x*d^2}
def enlargedGradientIdeal (f b c d : S[X]) (x : S) : Ideal S[X] :=
  gradientIdeal f b c d x ⊔ span {d^2} * (gradientIdeal f b c d x).radical
variable {B : Type*} [CommRing B] [Algebra S B]
lemma map_enlarged_le (f b c d : S[X]) (x : S) (y : B) (J : Ideal B)
    (hf : aeval y f = 0)
    (hb : aeval y (b^2+X*d^2) ∈ J)
    (hc : aeval y (c^2+C x*d^2) ∈ J)
    (hr : ∀ z ∈ (span {aeval y (b^2+X*d^2),aeval y (c^2+C x*d^2)}).radical,
      (aeval y d)^2*z ∈ J) :
    enlargedGradientIdeal f b c d x ≤ Ideal.comap (aeval y) J := by
  let H : Ideal B := span {aeval y (b^2+X*d^2),aeval y (c^2+C x*d^2)}
  have hi : gradientIdeal f b c d x ≤ Ideal.comap (aeval y) H := by
    apply span_le.mpr
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with hz|hz|hz
    · rw [hz]
      change aeval y f ∈ H
      rw [hf]; exact H.zero_mem
    · rw [hz]; exact subset_span (by simp)
    · rw [hz]; exact subset_span (by simp)
  have hir : (gradientIdeal f b c d x).radical ≤ Ideal.comap (aeval y) H.radical := by
    rw [Ideal.comap_radical]
    exact Ideal.radical_mono hi
  apply sup_le
  · apply span_le.mpr
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with hz|hz|hz
    · rw [hz]
      change aeval y f ∈ J
      rw [hf]; exact J.zero_mem
    · rw [hz]; exact hb
    · rw [hz]; exact hc
  · rw [Ideal.span_singleton_mul_le_iff]
    intro z hz
    change aeval y (d^2*z) ∈ J
    rw [map_mul,map_pow]
    exact hr _ (hir hz)
end Ideal
section Field
variable {Q : Type*} [Field Q]
lemma root_generates (p : Q[X]) : Algebra.adjoin Q {root p} = ⊤ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top]
  intro z
  obtain ⟨q,hq⟩ := AdjoinRoot.mk_surjective z
  exact ⟨q,by rw [aeval_eq]; exact hq⟩
lemma root_separable (p : Q[X]) [Fact (Irreducible p)] (hsep : p.Separable) :
    IsSeparable Q (AdjoinRoot p) := by
  have hp0 : p ≠ 0 := (Fact.out : Irreducible p).ne_zero
  have hr : IsSeparable Q (root p) := hsep.of_dvd
    (minpoly.dvd Q _ (AdjoinRoot.eval₂_root p))
  have hl : Algebra.adjoin Q {root p} ≤ (separableClosure Q (AdjoinRoot p)).toSubalgebra :=
    Algebra.adjoin_le (by intro z hz; obtain rfl := mem_singleton_iff.mp hz; exact hr)
  rw [root_generates] at hl
  exact ⟨fun z => hl (show z ∈ (⊤ : Subalgebra Q (AdjoinRoot p)) from trivial)⟩
end Field
section Realization
variable {K S Q : Type*} [CommRing K] [CommRing S] [IsDomain S]
  [IsPrincipalIdealRing S] [IsLocalRing S] [IsAlgClosed (IsLocalRing.ResidueField S)]
  [Algebra K S] [CharP S 2]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
include K in
theorem irreducible_realization (δ : Derivation K S S) (x : S) (hx : δ x=1)
    (f p w a b c d : S[X]) (hp : p.Monic)
    (hir : Irreducible (p.map (algebraMap S Q)))
    (hfactor : f=p*w) (hsep : (f.map (algebraMap S Q)).Separable)
    (hsq : f=a^2+C x*b^2+X*c^2+C x*X*d^2)
    (hder : f.derivative=c^2+C x*d^2)
    (z : S[X]) (hz : z ∈ enlargedGradientIdeal f b c d x)
    (t : AdjoinRoot (p.map (algebraMap S Q))) (ht : IsIntegral S t) :
    ∃ q : S[X], AdjoinRoot.mk (p.map (algebraMap S Q)) ((w*q).map (algebraMap S Q)) =
      AdjoinRoot.mk (p.map (algebraMap S Q)) (z.map (algebraMap S Q))*t := by
  let pg := p.map (algebraMap S Q)
  let : Fact (Irreducible pg) := ⟨hir⟩
  let L := AdjoinRoot pg
  let B := integralClosure S L
  let : Algebra K B := Algebra.compHom B (algebraMap K S)
  let : IsScalarTower K S B := of_algebraMap_eq' rfl
  have hps : pg.Separable := hsep.of_dvd (Polynomial.map_dvd _ (hfactor ▸ dvd_mul_right p w))
  let : IsSeparable Q L := root_separable pg hps
  let : FiniteDimensional Q L := (AdjoinRoot.powerBasis hir.ne_zero).finite
  let : IsDedekindDomain B := integralClosure.isDedekindDomain S Q L
  let : Module.Finite S B := IsIntegralClosure.finite S Q L B
  let : IsPrincipalIdealRing B := Conductor.integralClosure_isPrincipalIdealRing (S := S) (Q := Q) (L := L)
  have hsL : Injective (algebraMap S L) := by
    rw [algebraMap_eq S Q L]
    exact (algebraMap Q L).injective.comp (IsFractionRing.injective S Q)
  have hsB : Injective (algebraMap S B) := by
    intro a b h
    apply hsL
    simpa only [algebraMap_apply S B L] using congrArg (algebraMap B L) h
  let : CharP B 2 := charP_of_injective_algebraMap hsB 2
  let : IsTorsionFree S B := (Module.isTorsionFree_iff_algebraMap_injective).mpr hsB
  have hyi : IsIntegral S (root pg) := ⟨p,hp,by
    change aeval (root pg) p = 0
    rw [aeval_eq_of_algebra]
    exact AdjoinRoot.mk_self⟩
  let y : B := IsIntegralClosure.mk' B (root pg) hyi
  have hy : algebraMap B L y = root pg := IsIntegralClosure.algebraMap_mk' B _ hyi
  have hyint : IsIntegral S y := IsIntegralClosure.isIntegral S L y
  have hmin : minpoly S y = p := by
    apply Polynomial.map_injective _ (IsFractionRing.injective S Q)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions Q L hyint,hy,
      AdjoinRoot.minpoly_root hir.ne_zero,(hp.map _).leadingCoeff,inv_one,C_1,mul_one]
  have hygen : Algebra.adjoin Q {algebraMap B L y} = ⊤ := by rw [hy]; exact root_generates pg
  have hfy : aeval y f = 0 := by rw [hfactor,← hmin,map_mul,minpoly.aeval,zero_mul]
  have hsq' : (aeval y a)^2+algebraMap S B x*(aeval y b)^2+y*(aeval y c)^2+
      algebraMap S B x*y*(aeval y d)^2=0 := by
    simpa only [hsq,map_add,map_mul,map_pow,aeval_C,aeval_X] using hfy
  obtain ⟨hb,hc,hr⟩ := branch_conductor (Q := Q) (L := L) δ x hx y
    (aeval y a) (aeval y b) (aeval y c) (aeval y d) f w hygen
    (by rw [hmin]; exact hfactor) hsep (by simp only [hder,map_add,map_mul,map_pow,aeval_C]) hsq'
  have hm : aeval y z ∈ conductor S y * span {aeval y w} := by
    change z ∈ Ideal.comap (aeval y) (conductor S y * span {aeval y w})
    apply map_enlarged_le f b c d x y _ hfy ?_ ?_ ?_ hz
    · simpa only [map_add,map_mul,map_pow,aeval_X] using hb
    · simpa only [map_add,map_mul,map_pow,aeval_C] using hc
    · simpa only [map_add,map_mul,map_pow,aeval_X,aeval_C] using hr
  obtain ⟨u,hu,he⟩ := Ideal.mem_mul_span_singleton.mp hm
  let t' : B := IsIntegralClosure.mk' B t ht
  have hur := mem_conductor_iff.mp hu t'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hur
  obtain ⟨q,hq⟩ := hur
  change aeval y q = u*t' at hq
  refine ⟨q,?_⟩
  have hzb : aeval y (w*q) = aeval y z*t' := by
    rw [map_mul,hq,← he]
    ring
  have hh := congrArg (algebraMap B L) hzb
  have hev (v : S[X]) : algebraMap B L (aeval y v) =
      AdjoinRoot.mk pg (v.map (algebraMap S Q)) := by
    change (toAlgHom S B L) (aeval y v) = _
    rw [← aeval_algHom_apply]
    change aeval (algebraMap B L y) v = _
    rw [hy,aeval_eq_of_algebra]
  rw [map_mul (algebraMap B L),hev,hev,IsIntegralClosure.algebraMap_mk'] at hh
  exact hh
end Realization
end ReducedBranchConductor
namespace FactorNormalization
open Polynomial UniqueFactorizationMonoid
variable {S Q : Type*} [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
omit [IsDomain S] in
lemma lift_monic_factor {f : S[X]} (hf : f.Monic) {p : Q[X]}
    (hp : p.Monic) (hd : p ∣ (f).map (algebraMap S Q)) :
    ∃ q : S[X], q.Monic ∧ q.map (algebraMap S Q) = p := by
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd Q hf hd
  rw [hp.leadingCoeff,C_1,mul_one] at hq
  exact ⟨q,Polynomial.monic_of_injective (IsFractionRing.injective S Q)
    (hq ▸ hp),hq⟩
omit [IsDomain S] in
theorem exists_factors {f : S[X]} (hf : f.Monic)
    (hsep : ((f).map (algebraMap S Q)).Separable) :
    ∃ (s : Finset Q[X]) (p : s → S[X]),
      (∀ i, (p i).Monic ∧ (p i).map (algebraMap S Q) = i.val ∧ Irreducible i.val) ∧
      (∏ i, p i) = f := by
  classical
  let g := (f).map (algebraMap S Q)
  have hg : g.Monic := hf.map _
  let s : Finset Q[X] := ⟨normalizedFactors g,
    (squarefree_iff_nodup_normalizedFactors hg.ne_zero).mp hsep.squarefree⟩
  have hi (i : s) : Irreducible i.val ∧ i.val.Monic ∧ i.val ∣ g :=
    (Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp i.property
  choose p hpm hpe using fun i : s => lift_monic_factor hf (hi i).2.1 (hi i).2.2
  refine ⟨s,p,fun i => ⟨hpm i,hpe i,(hi i).1⟩,?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective S Q)
  rw [Polynomial.map_prod]
  simp_rw [hpe]
  have hp := leadingCoeff_mul_prod_normalizedFactors g
  rw [hg.leadingCoeff,C_1,one_mul] at hp
  change (∏ i : s, id (i : Q[X])) = g
  rw [Finset.prod_coe_sort]
  change ((normalizedFactors g).map id).prod = g
  simpa using hp
section Cofactors
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (p : ι → S[X])
def cofactor (i : ι) : S[X] := ∏ j ∈ univ.erase i, p j
omit [IsDomain S] [IsIntegrallyClosed S] in
lemma factor_mul_cofactor (i : ι) : p i * cofactor p i = ∏ j, p j := by
  classical
  exact Finset.mul_prod_erase univ p (mem_univ i)
omit [IsDomain S] [IsIntegrallyClosed S] in
lemma cofactor_dvd_of_ne {i j : ι} (h : i ≠ j) : p j ∣ cofactor p i := by
  classical
  apply Finset.dvd_prod_of_mem
  simp only [mem_erase,mem_univ,and_true]
  exact h.symm
end Cofactors
end FactorNormalization
namespace FactorNormalization
open Polynomial
section Reconstruct
variable {S Q ι : Type*} [CommRing S] [Field Q] [Algebra S Q]
  [Fintype ι] [DecidableEq ι]
variable (p : ι → S[X])
def component (i : ι) :
    AdjoinRoot (((∏ i, p i)).map (algebraMap S Q)) →ₐ[Q] AdjoinRoot (((p i).map (algebraMap S Q))) :=
  AdjoinRoot.algHomOfDvd Q _ _ (map_dvd (algebraMap S Q)
    (Finset.dvd_prod_of_mem p (mem_univ i)))
omit [DecidableEq ι] in
@[simp] lemma component_mk (i : ι) (q : Q[X]) :
    component p i (AdjoinRoot.mk (((∏ i, p i)).map (algebraMap S Q)) q) =
      AdjoinRoot.mk (((p i).map (algebraMap S Q))) q := by
  change (AdjoinRoot.algHomOfDvd Q _ _ _) _ = _
  rw [← aeval_eq,← aeval_algHom_apply,AdjoinRoot.algHomOfDvd_root,aeval_eq]
omit [DecidableEq ι] in
lemma components_injective
    (hcop : Pairwise (fun i j => IsCoprime (((p i).map (algebraMap S Q))) (((p j).map (algebraMap S Q))))) :
    Injective (fun z => fun i => component (Q := Q) p i z) := by
  intro z w h
  have hz : ∀ i, component p i (z-w) = 0 := by
    intro i
    rw [map_sub,sub_eq_zero]
    exact congrFun h i
  suffices z-w=0 from sub_eq_zero.mp this
  obtain ⟨q,hq⟩ := AdjoinRoot.mk_surjective (z-w)
  rw [← hq,mk_eq_zero]
  rw [Polynomial.map_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact hcop hij
  · intro i _
    apply mk_eq_zero.mp
    simpa only [← hq,component_mk] using hz i
theorem reconstruct (hcop : Pairwise (fun i j => IsCoprime (((p i).map (algebraMap S Q))) (((p j).map (algebraMap S Q)))))
    (z : AdjoinRoot (((∏ i, p i)).map (algebraMap S Q))) (q : ι → S[X])
    (hz : ∀ i, component p i z =
      AdjoinRoot.mk (((p i).map (algebraMap S Q))) ((cofactor p i * q i).map (algebraMap S Q))) :
    AdjoinRoot.mk (((∏ i, p i)).map (algebraMap S Q))
      ((∑ i, cofactor p i*q i).map (algebraMap S Q)) = z := by
  apply components_injective p hcop
  funext i
  dsimp only
  rw [component_mk,Polynomial.map_sum,map_sum]
  rw [sum_eq_single i]
  · exact (hz i).symm
  · intro j _ hji
    apply mk_eq_zero.mpr
    exact Polynomial.map_dvd (algebraMap S Q)
      (dvd_mul_of_dvd_left (cofactor_dvd_of_ne p hji) (q j))
  · intro hi
    exact (hi (mem_univ i)).elim
end Reconstruct
end FactorNormalization
namespace ReducedBranchConductor
open Polynomial FactorNormalization
section
variable {K S Q : Type*} [CommRing K] [CommRing S] [IsDomain S]
  [IsPrincipalIdealRing S] [IsLocalRing S] [IsAlgClosed (IsLocalRing.ResidueField S)]
  [Algebra K S] [CharP S 2]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
include K in
theorem reduced_local_realization (δ : Derivation K S S) (x : S) (hx : δ x=1)
    (f a b c d : S[X]) (hf : f.Monic)
    (hsep : (f.map (algebraMap S Q)).Separable)
    (hsq : f=a^2+C x*b^2+X*c^2+C x*X*d^2)
    (hder : f.derivative=c^2+C x*d^2)
    (z : S[X]) (hz : z ∈ enlargedGradientIdeal f b c d x)
    (t : AdjoinRoot (f.map (algebraMap S Q))) (ht : IsIntegral S t) :
    ∃ q : S[X], AdjoinRoot.mk (f.map (algebraMap S Q)) (q.map (algebraMap S Q)) =
      AdjoinRoot.mk (f.map (algebraMap S Q)) (z.map (algebraMap S Q))*t := by
  classical
  obtain ⟨s,p,hp,hprod⟩ := exists_factors hf hsep
  subst hprod
  have hfac (i : s) : (∏ j, p j) = p i * cofactor p i := (factor_mul_cofactor p i).symm
  have hcop : Pairwise (fun i j => IsCoprime
      ((p i).map (algebraMap S Q)) ((p j).map (algebraMap S Q))) := by
    intro i j hij
    have hh := hsep
    rw [hfac i,Polynomial.map_mul] at hh
    exact hh.isCoprime.of_isCoprime_of_dvd_right (Polynomial.map_dvd _ (cofactor_dvd_of_ne p hij))
  have ht' (i : s) : IsIntegral S (component (Q := Q) p i t) :=
    ht.map ((component (Q := Q) p i).restrictScalars S)
  have hr (i : s) := irreducible_realization δ x hx (∏j,p j) (p i) (cofactor p i)
    a b c d (hp i).1 (by rw [(hp i).2.1]; exact (hp i).2.2)
    (hfac i) hsep hsq hder z hz (component (Q := Q) p i t) (ht' i)
  choose q hq using hr
  refine ⟨∑ i, cofactor p i*q i,?_⟩
  apply reconstruct p hcop
  intro i
  rw [map_mul,component_mk]
  exact (hq i).symm
end
end ReducedBranchConductor
namespace ReducedBranchConductor
open Polynomial
section BaseChange
variable {S U : Type*} [CommRing S] [CommRing U] (ρ : S →+* U)
lemma gradient_map (f b c d : S[X]) (x : S) :
    Ideal.map (Polynomial.mapRingHom ρ) (gradientIdeal f b c d x) =
      gradientIdeal (f.map ρ) (b.map ρ) (c.map ρ) (d.map ρ) (ρ x) := by
  simp only [gradientIdeal,map_span,image_insert_eq,image_singleton,
    coe_mapRingHom,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C]
lemma enlarged_map_le (f b c d : S[X]) (x : S) :
    Ideal.map (Polynomial.mapRingHom ρ) (enlargedGradientIdeal f b c d x) ≤
      enlargedGradientIdeal (f.map ρ) (b.map ρ) (c.map ρ) (d.map ρ) (ρ x) := by
  rw [enlargedGradientIdeal,Ideal.map_sup,Ideal.map_mul,gradient_map]
  apply sup_le_sup le_rfl
  apply Ideal.mul_mono
  · simp only [map_span,image_singleton,coe_mapRingHom,Polynomial.map_pow]
    exact le_rfl
  · exact (Ideal.map_radical_le (Polynomial.mapRingHom ρ)).trans_eq (congrArg Ideal.radical (gradient_map ρ f b c d x))
end BaseChange
section LocalGlobal
variable {S Q : Type*} [CommRing S] [Field Q] [Algebra S Q]
lemma map_tower (U : Type*) [CommRing U] [Algebra S U] [Algebra U Q]
    [IsScalarTower S U Q] (f : S[X]) :
    f.map (algebraMap S Q) = (f.map (algebraMap S U)).map (algebraMap U Q) := by
  rw [map_map,← algebraMap_eq]
def genericChange (U : Type*) [CommRing U] [Algebra S U] [Algebra U Q]
    [IsScalarTower S U Q] (f : S[X]) :
    AdjoinRoot (f.map (algebraMap S Q)) ≃ₐ[Q]
      AdjoinRoot ((f.map (algebraMap S U)).map (algebraMap U Q)) :=
  AdjoinRoot.algEquivOfEq Q _ _ (map_tower U f)
lemma genericChange_mk (U : Type*) [CommRing U] [Algebra S U] [Algebra U Q]
    [IsScalarTower S U Q] (f p : S[X]) :
    genericChange U f (AdjoinRoot.mk _ (p.map (algebraMap S Q))) =
      AdjoinRoot.mk _ ((p.map (algebraMap S U)).map (algebraMap U Q)) := by
  have he : (genericChange (Q := Q) U f).toAlgHom.comp
      (mkₐ (f.map (algebraMap S Q))) =
      mkₐ ((f.map (algebraMap S U)).map (algebraMap U Q)) := by
    ext
    exact algEquivOfEq_root _ _ (map_tower U f)
  rw [← map_tower U p]
  exact AlgHom.congr_fun he _
end LocalGlobal
section Lattice
variable {S : Type*} [CommRing S] [IsDomain S]
lemma polynomial_lattice_local_global (f : S[X])
    (t : AdjoinRoot (f.map (algebraMap S (FractionRing S))))
    (hlocal : ∀ (P : Ideal S) [P.IsMaximal],
      ∃ q : (Localization.AtPrime P)[X],
        AdjoinRoot.mk _ (q.map (algebraMap (Localization.AtPrime P) (FractionRing S))) =
          genericChange (Localization.AtPrime P) f t) :
    ∃ q : S[X], AdjoinRoot.mk _ (q.map (algebraMap S (FractionRing S))) = t := by
  let E := AdjoinRoot (f.map (algebraMap S (FractionRing S)))
  let j : S[X] →ₐ[S] E := (mkₐ _).restrictScalars S |>.comp
    (Polynomial.mapAlgHom (ofId S (FractionRing S)))
  let N : Submodule S E := LinearMap.range j.toLinearMap
  let D : Ideal S := Submodule.comap (toSpanSingleton S E t) N
  have hD : D = ⊤ := by
    by_contra hn
    obtain ⟨P,hP,hDP⟩ := Ideal.exists_le_maximal D hn
    let := hP
    let U := Localization.AtPrime P
    obtain ⟨q,hq⟩ := hlocal P
    obtain ⟨s,hs,hsp⟩ := IsLocalization.integerNormalization_spec P.primeCompl q
    have hst : (s : S) • t ∈ N := by
      refine ⟨IsLocalization.integerNormalization P.primeCompl q,?_⟩
      change j _ = s • t
      apply (genericChange U f).injective
      change genericChange U f (AdjoinRoot.mk _ ((IsLocalization.integerNormalization P.primeCompl q).map (algebraMap S (FractionRing S)))) = _
      rw [genericChange_mk,hsp]
      change ((mkₐ _).restrictScalars S)
        (((Polynomial.mapAlgHom (ofId U (FractionRing S))).restrictScalars S) (s • q)) =
        ((genericChange U f).restrictScalars S) (s • t)
      rw [map_smul,map_smul,map_smul]
      exact congrArg (fun u => s • u) hq

    have hsD : s ∈ D := hst
    exact hs (hDP hsD)
  have ht : t ∈ N := by
    have hh : (1:S) ∈ D := by rw [hD]; trivial
    simpa only [D,Submodule.mem_comap,LinearMap.toSpanSingleton_apply,one_smul] using hh
  exact ht
end Lattice
section Residue
variable {K : Type*} [Field K] [IsAlgClosed K]
lemma polynomial_residue_algClosed (P : Ideal K[X]) [P.IsMaximal] :
    IsAlgClosed P.ResidueField := by
  let : FiniteType K P.ResidueField := FiniteType.of_surjective
    (toAlgHom K K[X] P.ResidueField) P.algebraMap_residueField_surjective
  let : Module.Finite K P.ResidueField := finite_of_finite_type_of_isJacobsonRing K P.ResidueField
  exact IsAlgClosed.of_ringEquiv K _ (RingEquiv.ofBijective (algebraMap K P.ResidueField)
    IsAlgClosed.algebraMap_bijective_of_isIntegral)
end Residue
section Global
variable {K S : Type*} [CommRing K] [CommRing S] [IsDomain S]
  [IsPrincipalIdealRing S] [Algebra K S] [CharP S 2]
theorem reduced_global_realization (δ : Derivation K S S) (x : S) (hx : δ x = 1)
    (hres : ∀ (P : Ideal S) [P.IsMaximal], IsAlgClosed P.ResidueField)
    (f a b c d : S[X]) (hf : f.Monic)
    (hsep : (f.map (algebraMap S (FractionRing S))).Separable)
    (hsq : f=a^2+C x*b^2+X*c^2+C x*X*d^2)
    (hder : f.derivative=c^2+C x*d^2)
    (z : S[X]) (hz : z ∈ enlargedGradientIdeal f b c d x)
    (t : AdjoinRoot (f.map (algebraMap S (FractionRing S)))) (ht : IsIntegral S t) :
    ∃ q : S[X], AdjoinRoot.mk _ (q.map (algebraMap S (FractionRing S))) =
      AdjoinRoot.mk _ (z.map (algebraMap S (FractionRing S)))*t := by
  apply polynomial_lattice_local_global
  intro P hP
  let U := Localization.AtPrime P
  let : IsAlgClosed (IsLocalRing.ResidueField U) := hres P
  let : CharP U 2 := charP_of_injective_algebraMap
    (IsLocalization.injective U P.primeCompl_le_nonZeroDivisors) 2
  let ρ := algebraMap S U
  let δ' := NormalizationDerivation.extendEtale (T := U) δ
  have hx' : δ' (ρ x) = 1 := by
    rw [NormalizationDerivation.extendEtale_algebraMap,hx,map_one]
  have ht' : IsIntegral U (genericChange U f t) :=
    (ht.map ((genericChange U f).restrictScalars S).toAlgHom).tower_top
  have hs' : (f.map ρ)= (a.map ρ)^2+C (ρ x)*(b.map ρ)^2+
      X*(c.map ρ)^2+C (ρ x)*X*(d.map ρ)^2 := by
    rw [hsq]
    simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X]
  have hd' : (f.map ρ).derivative = (c.map ρ)^2+C (ρ x)*(d.map ρ)^2 := by
    rw [Polynomial.derivative_map,hder]
    simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C]
  have hz' : z.map ρ ∈ enlargedGradientIdeal (f.map ρ) (b.map ρ) (c.map ρ) (d.map ρ) (ρ x) :=
    enlarged_map_le ρ f b c d x (Ideal.mem_map_of_mem (Polynomial.mapRingHom ρ) hz)
  obtain ⟨q,hq⟩ := reduced_local_realization δ' (ρ x) hx' (f.map ρ) (a.map ρ)
    (b.map ρ) (c.map ρ) (d.map ρ) (hf.map ρ) (by rw [← map_tower U f]; exact hsep)
    hs' hd' (z.map ρ) hz' (genericChange U f t) ht'
  refine ⟨q,?_⟩
  rw [map_mul,genericChange_mk]
  exact hq
end Global
end ReducedBranchConductor
end

section
namespace PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K : Type*} [Field K]
abbrev Plane := PlanePoly K
abbrev weight : Fin 2 → ℤ := fun _ => 1
abbrev H (d : ℤ) := Piece (K := K) weight d
def pieceCoordinates (d : ℤ) : H (K := K) d ≃ₗ[K] (DegreeIndex (Fin 2) d → K) where
  toFun p s := p.val.coeff s.val
  invFun b := ⟨∑ s : DegreeIndex (Fin 2) d, monomial s.val (b s), sum_degree_homogeneous d b⟩
  left_inv p := Subtype.ext (homogeneous_sum_degree p.property).symm
  right_inv b := funext (coeff_sum_degree d b)
  map_add' p q := by ext s; rfl
  map_smul' c p := by ext s; exact coeff_smul s.val c p.val
instance piece_finite (d : ℤ) : Module.Finite K (H (K := K) d) :=
  Module.Finite.of_injective (pieceCoordinates d).toLinearMap (pieceCoordinates d).injective
lemma degree_fin_two (s : Fin 2 →₀ ℕ) : s.degree = s 0+s 1 := by
  rw [Finsupp.degree_eq_sum]
  exact Fin.sum_univ_two s
def degreeIndexEquiv (n : ℕ) : DegreeIndex (Fin 2) (n : ℤ) ≃ Fin (n+1) where
  toFun s := ⟨s.val 0, by
    have hs : s.val 0+s.val 1 = n := by exact_mod_cast degree_fin_two s.val ▸ s.property
    omega⟩
  invFun i := ⟨equivFunOnFinite.symm (fun j => if j=0 then i.val else n-i.val), by
    rw [degree_fin_two]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ↓reduceIte, Fin.isValue]
    have hh : (1 : Fin 2) ≠ 0 := by decide
    simp only [hh, ↓reduceIte]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    have hs : s.val 0+s.val 1 = n := by exact_mod_cast degree_fin_two s.val ▸ s.property
    fin_cases i
    · simp
    · simp only [Finsupp.coe_equivFunOnFinite_symm]
      change (if (1 : Fin 2) = 0 then s.val 0 else n - s.val 0) = s.val 1
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      omega
  right_inv i := by
    apply Fin.ext
    simp
lemma finrank_piece (d : ℤ) : finrank K (H (K := K) d) = (d+1).toNat := by
  rw [(pieceCoordinates d).finrank_eq, Module.finrank_pi]
  by_cases hd : 0 ≤ d
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [card_congr (degreeIndexEquiv n), card_fin]
    omega
  · have : IsEmpty (DegreeIndex (Fin 2) d) := ⟨fun s => by
      have hs : (0 : ℤ) ≤ s.val.degree := by positivity
      exact hd (s.property ▸ hs)⟩
    have hc : card (DegreeIndex (Fin 2) d) = 0 := Fintype.card_eq_zero
    rw [hc]
    omega
end PlaneHilbert
namespace PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K : Type*} [Field K]
def varMul (i : Fin 2) (n : ℕ) :
    H (K := K) (n : ℤ) →ₗ[K] H (K := K) ((n+1 : ℕ) : ℤ) where
  toFun p := ⟨X i * p.val, by
    have hh := (homogeneous_intWeight (isHomogeneous_X K i)).mul p.property
    change (X i * p.val).IsWeightedHomogeneous weight ((n+1 : ℕ) : ℤ)
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hh⟩
  map_add' p q := Subtype.ext (mul_add _ _ _)
  map_smul' c p := Subtype.ext (mul_smul_comm _ _ _)
lemma varMul_injective (i : Fin 2) (n : ℕ) :
    Injective (varMul (K := K) i n) := by
  intro p q h
  apply Subtype.ext
  exact mul_left_cancel₀ (X_ne_zero i) (congrArg Subtype.val h)
lemma piece_degreeOf_le {n : ℕ} (p : H (K := K) (n : ℤ)) (i : Fin 2) :
    p.val.degreeOf i ≤ n :=
  (degreeOf_le_totalDegree _ _).trans (intWeight_homogeneous p.property).totalDegree_le
theorem exists_varMul_outside {n : ℕ} (W : Submodule K (H (K := K) (n : ℤ)))
    (hW : W ≠ ⊥) :
    ∃ p ∈ W, varMul 0 n p ∉ W.map (varMul 1 n) := by
  classical
  obtain ⟨p,hp,hp0⟩ := W.ne_bot_iff.mp hW
  have hpv : p.val ≠ 0 := fun h => hp0 (Subtype.ext h)
  let P : ℕ → Prop := fun j => ∃ v ∈ W, v.val ≠ 0 ∧ v.val.degreeOf 0 = j
  have he : P (p.val.degreeOf 0) := ⟨p,hp,hpv,rfl⟩
  have hb := piece_degreeOf_le p 0
  obtain ⟨q,hq,hq0,hqm⟩ := Nat.findGreatest_spec hb he
  refine ⟨q,hq,?_⟩
  rintro ⟨z,hz,heq⟩
  have hz0 : z.val ≠ 0 := by
    intro h
    have hh := congrArg Subtype.val heq
    change X 1 * z.val = X 0 * q.val at hh
    rw [h,mul_zero] at hh
    exact (mul_ne_zero (X_ne_zero 0) hq0) hh.symm
  have hzm : z.val.degreeOf 0 ≤ Nat.findGreatest P n :=
    Nat.le_findGreatest (piece_degreeOf_le z 0) ⟨z,hz,hz0,rfl⟩
  have hh := congrArg (fun v : H (K := K) ((n+1 : ℕ) : ℤ) => v.val.degreeOf 0) heq
  change (X 1 * z.val).degreeOf 0 = (X 0 * q.val).degreeOf 0 at hh
  rw [mul_comm (X 1), degreeOf_mul_X_of_ne _ (by decide : (0 : Fin 2) ≠ 1),
    mul_comm (X 0), (degreeOf_mul_X_eq_degreeOf_add_one_iff 0 q.val).mpr hq0] at hh
  omega
lemma finrank_varMul_sup {n : ℕ} (W : Submodule K (H (K := K) (n : ℤ)))
    (hW : W ≠ ⊥) :
    finrank K W + 1 ≤
      finrank K ↥(W.map (varMul 0 n) ⊔ W.map (varMul 1 n)) := by
  obtain ⟨p,hp,hnot⟩ := exists_varMul_outside W hW
  have hlt : W.map (varMul 1 n) < W.map (varMul 0 n) ⊔ W.map (varMul 1 n) := by
    refine lt_of_le_of_ne le_sup_right ?_
    intro heq
    apply hnot
    rw [heq]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hp)
  have hf := Submodule.finrank_strictMono hlt
  dsimp only at hf
  rw [← (Submodule.equivMapOfInjective (varMul 1 n) (varMul_injective 1 n) W).finrank_eq] at hf
  omega
end PlaneHilbert
namespace PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K : Type*} [Field K]
lemma homogeneous_factor_right {a b : Plane (K := K)} {e t : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (h0 : a ≠ 0)
    (hab : (a*b).IsWeightedHomogeneous weight t) :
    b.IsWeightedHomogeneous weight (t-e) := by
  have hh := weightedHomogeneousComponent_eq_self hab
  rw [project_mul weight ha] at hh
  have hb : weightedHomogeneousComponent weight (t-e) b = b := mul_left_cancel₀ h0 hh
  rw [← hb]
  exact weightedHomogeneousComponent_mem weight b (t-e)
lemma mulPiece_injective {a : Plane (K := K)} {e : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (ha0 : a ≠ 0) (t : ℤ) :
    Injective (mulPiece weight ha t) := by
  intro p q h
  apply Subtype.ext
  exact mul_left_cancel₀ ha0 (congrArg Subtype.val h)
noncomputable abbrev multiplicationRange {a : Plane (K := K)} {e : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (t : ℤ) :=
  LinearMap.range (mulPiece weight ha t)
lemma finrank_multiplicationRange {a : Plane (K := K)} {e : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (ha0 : a ≠ 0) (t : ℤ) :
    finrank K (multiplicationRange ha t) = (t-e+1).toNat := by
  rw [LinearMap.finrank_range_of_inj (mulPiece_injective ha ha0 t), finrank_piece]
lemma multiplicationRange_inf {a b : Plane (K := K)} {e f : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (hb : b.IsWeightedHomogeneous weight f)
    (hb0 : b ≠ 0) (hab : IsRelPrime a b) (t : ℤ) :
    multiplicationRange ha t ⊓ multiplicationRange hb t =
      multiplicationRange (ha.mul hb) t := by
  ext p
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have huv : a*u.val = b*v.val := congrArg Subtype.val (hu.trans hv.symm)
    have hd : b ∣ u.val := hab.symm.dvd_of_dvd_mul_left ⟨v,huv⟩
    obtain ⟨w,hw⟩ := hd
    have hbw : (b*w).IsWeightedHomogeneous weight (t-e) := hw ▸ u.property
    have hwh := homogeneous_factor_right hb hb0 hbw
    have hh : (t-e)-f = t-(e+f) := by ring
    rw [hh] at hwh
    refine ⟨⟨w,hwh⟩,?_⟩
    apply Subtype.ext
    change (a*b)*w = p.val
    rw [mul_assoc, ← hw]
    exact congrArg Subtype.val hu
  · rintro ⟨w,hw⟩
    have hbw : (b*w.val).IsWeightedHomogeneous weight (t-e) := by
      convert hb.mul w.property using 1; ring
    have haw : (a*w.val).IsWeightedHomogeneous weight (t-f) := by
      convert ha.mul w.property using 1; ring
    constructor
    · refine ⟨⟨b*w.val,hbw⟩,?_⟩
      apply Subtype.ext
      change a*(b*w.val) = p.val
      rw [← mul_assoc]
      exact congrArg Subtype.val hw
    · refine ⟨⟨a*w.val,haw⟩,?_⟩
      apply Subtype.ext
      change b*(a*w.val) = p.val
      rw [← mul_assoc, mul_comm b a]
      exact congrArg Subtype.val hw
end PlaneHilbert
end

section
namespace PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
def filtered (q : Plane (K := K) →ₐ[K] R) : ℕ → Submodule K R
  | 0 => ⊥
  | n+1 => (restrictTotalDegree (Fin 2) K n).map q.toLinearMap
instance filtered_finite (q : Plane (K := K) →ₐ[K] R) (n : ℕ) :
    Module.Finite K (filtered q n) := by
  cases n with
  | zero => exact inferInstanceAs (Module.Finite K (⊥ : Submodule K R))
  | succ n => exact Module.Finite.map _ _
lemma mem_filtered_succ (q : Plane (K := K) →ₐ[K] R) (n : ℕ) (z : R) :
    z ∈ filtered q (n+1) ↔ ∃ p : Plane (K := K), p.totalDegree ≤ n ∧ q p = z := by
  simp only [filtered,Submodule.mem_map,mem_restrictTotalDegree,AlgHom.toLinearMap_apply]
lemma filtered_mono (q : Plane (K := K) →ₐ[K] R) : Monotone (filtered q) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact bot_le
  | succ n =>
    intro z hz
    obtain ⟨p,hp,rfl⟩ := (mem_filtered_succ q n z).mp hz
    exact (mem_filtered_succ q (n+1) _).mpr ⟨p,by omega,rfl⟩
lemma homogeneous_mem_filtered (q : Plane (K := K) →ₐ[K] R) {n : ℕ}
    (p : H (K := K) (n : ℤ)) : q p.val ∈ filtered q (n+1) := by
  exact (mem_filtered_succ q n _).mpr
    ⟨p.val,(intWeight_homogeneous p.property).totalDegree_le,rfl⟩
lemma mul_X_filtered (q : Plane (K := K) →ₐ[K] R) (i : Fin 2) {n : ℕ}
    {z : R} (hz : z ∈ filtered q n) : q (X i) * z ∈ filtered q (n+1) := by
  cases n with
  | zero =>
    have hz0 : z = 0 := hz
    simp [hz0]
  | succ n =>
    obtain ⟨p,hp,rfl⟩ := (mem_filtered_succ q n z).mp hz
    apply (mem_filtered_succ q (n+1) _).mpr
    refine ⟨X i*p,?_,map_mul _ _ _⟩
    have hx : (X i : Plane (K := K)).totalDegree = 1 := totalDegree_X i
    exact (totalDegree_mul _ _).trans (by rw [hx]; omega)
def topComponent (n : ℕ) : Plane (K := K) →ₗ[K] H (K := K) (n : ℤ) :=
  (homogeneousComponent n).codRestrict _ (fun p =>
    homogeneous_intWeight (homogeneousComponent_isHomogeneous n p))
lemma sub_topComponent_degree {p : Plane (K := K)} {n : ℕ}
    (hp : p.totalDegree ≤ n+1) : (p-(topComponent (n+1) p).val).totalDegree ≤ n := by
  classical
  apply Finset.sup_le
  intro s hs
  have hc : (p-(topComponent (n+1) p).val).coeff s ≠ 0 := mem_support_iff.mp hs
  change s.degree ≤ n
  by_contra! hn
  apply hc
  change (p-homogeneousComponent (n+1) p).coeff s = 0
  rw [coeff_sub,coeff_homogeneousComponent]
  by_cases he : s.degree = n+1
  · simp [he]
  · have hlt : p.totalDegree < s.degree := by omega
    simp [he,coeff_eq_zero_of_totalDegree_lt hlt]
lemma sub_topComponent_mem_filtered (q : Plane (K := K) →ₐ[K] R)
    {p : Plane (K := K)} {n : ℕ} (hp : p.totalDegree ≤ n) :
    q p - q (topComponent n p).val ∈ filtered q n := by
  cases n with
  | zero =>
    have he : p = (topComponent 0 p).val := by
      change p = homogeneousComponent 0 p
      rw [homogeneousComponent_zero]
      exact (totalDegree_eq_zero_iff_eq_C).mp (Nat.eq_zero_of_le_zero hp)
    rw [← he, sub_self]
    exact (filtered q 0).zero_mem
  | succ n =>
    exact (mem_filtered_succ q n _).mpr
      ⟨p-(topComponent (n+1) p).val,sub_topComponent_degree hp,map_sub _ _ _⟩
def leadingMap (q : Plane (K := K) →ₐ[K] R) (n : ℕ) :
    H (K := K) (n : ℤ) →ₗ[K] R ⧸ filtered q n :=
  (filtered q n).mkQ.comp (q.toLinearMap.comp (H (K := K) (n : ℤ)).subtype)
noncomputable abbrev leadingRelations (q : Plane (K := K) →ₐ[K] R) (n : ℕ) :
    Submodule K (H (K := K) (n : ℤ)) := ker (leadingMap q n)
lemma mem_leadingRelations (q : Plane (K := K) →ₐ[K] R) (n : ℕ)
    (p : H (K := K) (n : ℤ)) : p ∈ leadingRelations q n ↔ q p.val ∈ filtered q n := by
  simp only [leadingRelations,LinearMap.mem_ker,leadingMap,LinearMap.comp_apply,
    Submodule.subtype_apply,AlgHom.toLinearMap_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
lemma varMul_leadingRelations (q : Plane (K := K) →ₐ[K] R) (i : Fin 2) (n : ℕ) :
    (leadingRelations q n).map (varMul i n) ≤ leadingRelations q (n+1) := by
  rintro _ ⟨p,hp,rfl⟩
  change p ∈ leadingRelations q n at hp
  rw [mem_leadingRelations] at hp ⊢
  change q (X i*p.val) ∈ _
  rw [map_mul]
  exact mul_X_filtered q i hp
lemma leadingMap_range (q : Plane (K := K) →ₐ[K] R) (n : ℕ) :
    LinearMap.range (leadingMap q n) = (filtered q (n+1)).map (filtered q n).mkQ := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨q p.val,homogeneous_mem_filtered q p,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (mem_filtered_succ q n r).mp hr
    refine ⟨topComponent n p,?_⟩
    change Submodule.Quotient.mk (q (topComponent n p).val) = Submodule.Quotient.mk (q p)
    apply (Submodule.Quotient.eq _).mpr
    simpa only [neg_sub] using (filtered q n).neg_mem (sub_topComponent_mem_filtered q hp)
def filteredH (q : Plane (K := K) →ₐ[K] R) (n : ℕ) : ℕ :=
  finrank K (H (K := K) (n : ℤ) ⧸ leadingRelations q n)
lemma filteredH_add_rank (q : Plane (K := K) →ₐ[K] R) (n : ℕ) :
    filteredH q n + finrank K (filtered q n) = finrank K (filtered q (n+1)) := by
  let f := (filtered q n).mkQ.domRestrict (filtered q (n+1))
  have hr : LinearMap.range f = LinearMap.range (leadingMap q n) := by
    rw [leadingMap_range,LinearMap.range_domRestrict]
  have hk : ker f = (filtered q n).comap (filtered q (n+1)).subtype := by
    simp only [f,LinearMap.domRestrict,LinearMap.ker_comp,Submodule.ker_mkQ]
  have hh := f.finrank_range_add_finrank_ker
  rw [hr,hk,(Submodule.comapSubtypeEquivOfLe (filtered_mono q (Nat.le_succ n))).finrank_eq] at hh
  unfold filteredH
  rw [(leadingMap q n).quotKerEquivRange.finrank_eq]
  exact hh
end PlaneHilbert
namespace PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K : Type*} [Field K]
variable (W : (n : ℕ) → Submodule K (H (K := K) (n : ℤ)))
def quotientH (n : ℕ) : ℕ := finrank K (H (K := K) (n : ℤ) ⧸ W n)
lemma quotientH_add_rank (n : ℕ) : quotientH W n + finrank K (W n) = n+1 := by
  rw [quotientH, Submodule.finrank_quotient_add_finrank, finrank_piece]
  omega
lemma quotientH_le (n : ℕ) : quotientH W n ≤ n+1 := by
  have := quotientH_add_rank W n
  omega
variable (hW : ∀ (i : Fin 2) (n : ℕ), (W n).map (varMul i n) ≤ W (n+1))
include hW in
lemma quotientH_succ_le_of_deficit {n : ℕ}
    (hn : quotientH W n < n+1) : quotientH W (n+1) ≤ quotientH W n := by
  have h0 : W n ≠ ⊥ := by
    intro h
    have hh := quotientH_add_rank W n
    rw [h, finrank_bot] at hh
    omega
  have hh := finrank_varMul_sup (W n) h0
  have hl : finrank K ↥((W n).map (varMul 0 n) ⊔ (W n).map (varMul 1 n)) ≤
      finrank K (W (n+1)) := Submodule.finrank_mono (sup_le (hW 0 n) (hW 1 n))
  have h1 := quotientH_add_rank W n
  have h2 := quotientH_add_rank W (n+1)
  omega
include hW in
lemma quotientH_le_of_deficit {n m : ℕ}
    (hn : quotientH W n < n+1) (hnm : n ≤ m) : quotientH W m ≤ quotientH W n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
    exact (quotientH_succ_le_of_deficit W hW (by omega : quotientH W m < m+1)).trans ih
include hW in
lemma quotientH_normalized {n m : ℕ} (hnm : n ≤ m) :
    (n+1) * quotientH W m ≤ (m+1) * quotientH W n := by
  rcases (quotientH_le W n).eq_or_lt with he|hl
  · rw [he]
    have := quotientH_le W m
    nlinarith
  · have hh := quotientH_le_of_deficit W hW hl hnm
    nlinarith
theorem quotientH_coprime_bound
    {a b : Plane (K := K)} {e f : ℤ}
    (ha : a.IsWeightedHomogeneous weight e) (hb : b.IsWeightedHomogeneous weight f)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : IsRelPrime a b) (n : ℕ)
    (haW : multiplicationRange ha (n : ℤ) ≤ W n)
    (hbW : multiplicationRange hb (n : ℤ) ≤ W n) :
    quotientH W n + ((n : ℤ)-e+1).toNat + ((n : ℤ)-f+1).toNat ≤
      n+1 + ((n : ℤ)-(e+f)+1).toNat := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq
    (multiplicationRange ha (n : ℤ)) (multiplicationRange hb (n : ℤ))
  rw [multiplicationRange_inf ha hb hb0 hab,
    finrank_multiplicationRange ha ha0, finrank_multiplicationRange hb hb0,
    finrank_multiplicationRange (ha.mul hb) (mul_ne_zero ha0 hb0)] at hh
  have hl : finrank K ↥(multiplicationRange ha (n : ℤ) ⊔
      multiplicationRange hb (n : ℤ)) ≤ finrank K (W n) :=
    Submodule.finrank_mono (sup_le haW hbW)
  have heq := quotientH_add_rank W n
  omega
end PlaneHilbert
namespace PlaneHilbert
open Finset
variable (h : ℕ → ℕ)
def hSum (n : ℕ) : ℕ := ∑ i ∈ range n, h i
lemma hSum_succ (n : ℕ) : hSum h (n+1) = hSum h n + h n := sum_range_succ _ _
lemma hSum_double_le
    (hnorm : ∀ n m, n ≤ m → (n+1)*h m ≤ (m+1)*h n) (n : ℕ) :
    hSum h (2*n) ≤ 4*hSum h n := by
  induction n with
  | zero => simp [hSum]
  | succ n ih =>
    have h1 := hnorm n (2*n) (by omega)
    have h2 := hnorm n (2*n+1) (by omega)
    have hh : h (2*n) + h (2*n+1) ≤ 4*h n := by nlinarith
    rw [show 2*(n+1) = (2*n+1)+1 by omega, hSum_succ, hSum_succ, hSum_succ]
    omega
lemma hSum_half_length (B : ℕ)
    (hle : ∀ n, h n ≤ n+1)
    (hdec : ∀ n m, h n < n+1 → n ≤ m → h m ≤ h n)
    (htail : ∀ n, B ≤ n → h n ≤ 2*B-n) :
    hSum h (2*B) ≤ 2*hSum h B := by
  have hp : ∀ i ∈ range B, h (B+i) ≤ h (B-1-i) := by
    intro i hi
    have hiB := mem_range.mp hi
    rcases (hle (B-1-i)).eq_or_lt with he|hl
    · rw [he]
      have ht := htail (B+i) (by omega)
      omega
    · exact hdec (B-1-i) (B+i) hl (by omega)
  have hs := sum_le_sum hp
  rw [sum_range_reflect] at hs
  have he : hSum h (2*B) = hSum h B + ∑ i ∈ range B, h (B+i) := by
    rw [show 2*B = B+B by omega, hSum, sum_range_add]
    rfl
  rw [he]
  dsimp only [hSum] at *
  omega
end PlaneHilbert
namespace PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
lemma mul_filtered_by_homogeneous (q : Plane (K := K) →ₐ[K] R) {n m : ℕ}
    {z : R} (hz : z ∈ filtered q n) (p : H (K := K) (m : ℤ)) :
    z * q p.val ∈ filtered q (n+m) := by
  cases n with
  | zero =>
    have hz0 : z = 0 := hz
    simp [hz0]
  | succ n =>
    obtain ⟨a,ha,rfl⟩ := (mem_filtered_succ q n z).mp hz
    rw [show n+1+m = (n+m)+1 by omega]
    apply (mem_filtered_succ q (n+m) _).mpr
    refine ⟨a*p.val,?_,map_mul _ _ _⟩
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add ha (intWeight_homogeneous p.property).totalDegree_le)
lemma multiplicationRange_le_leading (q : Plane (K := K) →ₐ[K] R)
    {a : Plane (K := K)} {e : ℕ} (ha : a.IsWeightedHomogeneous weight (e : ℤ))
    (hqa : q a ∈ filtered q e) (n : ℕ) :
    multiplicationRange ha (n : ℤ) ≤ leadingRelations q n := by
  rintro _ ⟨p,rfl⟩
  rw [mem_leadingRelations]
  change q (a*p.val) ∈ _
  rw [map_mul]
  by_cases hen : e ≤ n
  · let p' : H (K := K) ((n-e : ℕ) : ℤ) := ⟨p.val, by
      have hh : (n : ℤ)-e = ((n-e : ℕ) : ℤ) := by omega
      exact hh ▸ p.property⟩
    have hh := mul_filtered_by_homogeneous q hqa p'
    simpa only [Nat.add_sub_of_le hen] using hh
  · have hr : finrank K (H (K := K) ((n : ℤ)-e)) = 0 := by
      rw [finrank_piece]; omega
    obtain ⟨c,hc,hcp⟩ := Module.finrank_eq_zero_iff.mp hr p
    have hp0 : p = 0 := (smul_eq_zero.mp hcp).resolve_left hc
    rw [hp0]
    simp
lemma filtered_rank_eq_hSum (q : Plane (K := K) →ₐ[K] R) (n : ℕ) :
    finrank K (filtered q n) = hSum (filteredH q) n := by
  induction n with
  | zero =>
    change finrank K (⊥ : Submodule K R) = 0
    exact finrank_bot K R
  | succ n ih =>
    rw [hSum_succ,← ih]
    have := filteredH_add_rank q n
    omega
lemma filtered_eq_top_of_tail (q : Plane (K := K) →ₐ[K] R)
    (hq : Surjective q) (N : ℕ)
    (hz : ∀ n, N ≤ n → filteredH q n = 0) : filtered q N = ⊤ := by
  have he : ∀ n, N ≤ n → filtered q n = filtered q N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hh := filteredH_add_rank q n
      rw [hz n hn,zero_add] at hh
      exact (Submodule.eq_of_le_of_finrank_eq (filtered_mono q (Nat.le_succ n)) hh).symm.trans ih
  apply top_unique
  intro z _
  obtain ⟨p,rfl⟩ := hq z
  have hm : q p ∈ filtered q (max N (p.totalDegree+1)) :=
    filtered_mono q (le_max_right ..)
      ((mem_filtered_succ q p.totalDegree (q p)).mpr ⟨p,le_rfl,rfl⟩)
  rwa [he _ (le_max_left ..)] at hm
theorem finite_interpolation_half (q : Plane (K := K) →ₐ[K] R)
    (hq : Surjective q) {a b : Plane (K := K)} {e f B : ℕ}
    (ha : a.IsWeightedHomogeneous weight (e : ℤ))
    (hb : b.IsWeightedHomogeneous weight (f : ℤ))
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : IsRelPrime a b)
    (hqa : q a ∈ filtered q e) (hqb : q b ∈ filtered q f)
    (he : e ≤ B+1) (hf : f ≤ B+1) (hef : e+f ≤ 2*B+1) :
    filtered q (2*B) = ⊤ ∧ finrank K R ≤ 2*finrank K (filtered q B) := by
  have ht : ∀ n, B ≤ n → filteredH q n ≤ 2*B-n := by
    intro n hn
    have hh := quotientH_coprime_bound (leadingRelations q) ha hb ha0 hb0 hab n
      (multiplicationRange_le_leading q ha hqa n)
      (multiplicationRange_le_leading q hb hqb n)
    change filteredH q n + _ + _ ≤ _ at hh
    omega
  have htop := filtered_eq_top_of_tail q hq (2*B) (by
    intro n hn
    have hh := ht n (by omega)
    omega)
  refine ⟨htop,?_⟩
  have hh := hSum_half_length (filteredH q) B
    (quotientH_le (leadingRelations q))
    (fun n m hn hnm => quotientH_le_of_deficit (leadingRelations q)
      (varMul_leadingRelations q) hn hnm) ht
  rw [← filtered_rank_eq_hSum, ← filtered_rank_eq_hSum, htop,finrank_top] at hh
  exact hh
lemma filtered_rank_double_le (q : Plane (K := K) →ₐ[K] R) (n : ℕ) :
    finrank K (filtered q (2*n)) ≤ 4*finrank K (filtered q n) := by
  rw [filtered_rank_eq_hSum, filtered_rank_eq_hSum]
  exact hSum_double_le (filteredH q)
    (fun n m hnm => quotientH_normalized (leadingRelations q)
      (varMul_leadingRelations q) hnm) n
end PlaneHilbert
namespace LowPlane
open MvPolynomial
variable {K : Type*} [Field K]
abbrev Index (B : ℕ) := {s : Fin 2 →₀ ℕ // s.degree < B}
instance index_finite (B : ℕ) : Finite (Index B) := by
  apply @Set.Finite.to_subtype (Fin 2 →₀ ℕ) {s | s.degree < B}
  exact (Finsupp.finite_of_degree_le B).subset (fun _ h => Nat.le_of_lt h)
instance index_fintype (B : ℕ) : Fintype (Index B) := Fintype.ofFinite _
lemma plane_degree (s : Fin 2 →₀ ℕ) : s.degree = s 0+s 1 := by
  change s.sum (fun _ a => a) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_two]
def indexEquiv (B : ℕ) : Index B ≃ {p : Fin (B+1) × Fin (B+1) // p.1 < p.2} where
  toFun s := ⟨(⟨s.val 0,by have h:=s.property; rw [plane_degree] at h; omega⟩,
    ⟨s.val 0+s.val 1+1,by have h:=s.property; rw [plane_degree] at h; omega⟩),by simp⟩
  invFun p := ⟨Finsupp.single 0 p.val.1.val+Finsupp.single 1 (p.val.2.val-p.val.1.val-1),by
    rw [plane_degree]
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,single_eq_of_ne (show (0 : Fin 2) ≠ 1 from by decide),
      single_eq_of_ne (show (1 : Fin 2) ≠ 0 from by decide),add_zero,zero_add]
    have h:=p.property; have h':=p.val.2.isLt
    change p.val.1.val < p.val.2.val at h
    omega⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    fin_cases i
    · simp
    · simp; omega
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · simp
    · simp only [Finsupp.add_apply,Finsupp.single_eq_same,
        single_eq_of_ne (show (0 : Fin 2) ≠ 1 from by decide),
        single_eq_of_ne (show (1 : Fin 2) ≠ 0 from by decide),add_zero,zero_add]
      have h:=p.property
      change p.val.1.val < p.val.2.val at h
      omega
lemma card_index (B : ℕ) : card (Index B) = (B+1).choose 2 := by
  rw [card_congr (indexEquiv B),Fintype.card_subtype]
  simpa only [card_fin] using Fintype.card_product_filter_lt (α := Fin (B+1))
lemma expansion {B : ℕ} (p : PlanePoly K)
    (hp : ∀ s ∈ p.support, s.degree < B) :
    p = ∑ s : Index B, p.coeff s.val • monomial s.val (1 : K) := by
  classical
  ext t
  rw [coeff_sum]
  by_cases ht : t.degree < B
  · rw [sum_eq_single (⟨t,ht⟩ : Index B)]
    · simp
    · intro s _ hs
      have he : s.val ≠ t := fun h => hs (Subtype.ext h)
      simp [coeff_monomial,he]
    · simp
  · have hz : p.coeff t=0 := by
      by_contra hn
      exact ht (hp t (mem_support_iff.mpr hn))
    rw [hz]
    symm
    apply sum_eq_zero
    intro s _
    have he : s.val ≠ t := fun he => ht (he ▸ s.property)
    simp [coeff_monomial,he]
lemma remainder_expansion {B : ℕ} (p t : PlanePoly K)
    (hp : ∀ s, B ≤ s.degree → p.coeff s = t.coeff s) :
    p = t + ∑ s : Index B, (p-t).coeff s.val • monomial s.val (1 : K) := by
  have h := expansion (p-t) (by
    intro s hs
    have hc := mem_support_iff.mp hs
    rw [coeff_sub,sub_ne_zero] at hc
    exact lt_of_not_ge (fun hh => hc (hp s hh)))
  rw [← h]
  abel
end LowPlane
namespace LinearParameters
open Module
variable {K L S ι κ : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup S] [Module L S] [Fintype ι] [Fintype κ]
lemma independent_coefficients_mem (F : IntermediateField K L) (c : Basis κ L S)
    (v : ι → S) (hv : LinearIndependent L v) (x : ι → L)
    (hvc : ∀ i j, c.repr (v i) j ∈ F)
    (hx : ∀ j, c.repr (∑ i, x i • v i) j ∈ F) : ∀ i, x i ∈ F := by
  classical
  have ht : (⊤ : Submodule L S) ≤ Submodule.span L (range v ∪ range c) := by
    rw [← c.span_eq]
    exact Submodule.span_mono Set.subset_union_right
  let hs : range v ⊆ range v ∪ range c := Set.subset_union_left
  let b := Basis.extendLe hv.linearIndepOn_id hs ht
  let j : ι → hv.linearIndepOn_id.extend hs :=
    fun i => ⟨v i,hv.linearIndepOn_id.subset_extend hs ⟨i,rfl⟩⟩
  have hj : Injective j := by
    intro i i' he
    exact hv.injective (congrArg Subtype.val he)
  have hb : ∀ i, b (j i) = v i := fun i => Basis.extendLe_apply_self ..
  have hbc : ∀ i t, c.repr (b t) i ∈ F := by
    intro i t
    have hh := Basis.extendLe_subset hv.linearIndepOn_id hs ht
      (mem_range_self t)
    rcases hh with ⟨a,ha⟩|⟨a,ha⟩
    · rw [← ha]; exact hvc a i
    · rw [← ha,c.repr_self]
      by_cases h : a=i <;> simp [h]
  have hh := BasisFieldRecovery.repr_mem F b c hbc _ hx
  intro i
  have he : b.repr (∑ a, x a • v a) (j i) = x i := by
    simp only [← hb,map_sum,map_smul,Basis.repr_self,finsetSum_apply,
      Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
    simp only [hj.eq_iff]
    simp
  rw [← he]
  exact hh (j i)
end LinearParameters
end

section
namespace LinearParameters
open Module
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {S ι κ : Type*} [AddCommGroup S] [Module L S] [Fintype ι] [Fintype κ]
theorem add_constrained_parameters (F : IntermediateField K L) (n : ℕ)
    (hF : trdeg K F ≤ (n : Cardinal)) (c : Basis κ L S)
    (v : ι → S) (x : ι → L) (hvc : ∀ i j, c.repr (v i) j ∈ F)
    (hx : ∀ j, c.repr (∑ i, x i • v i) j ∈ F) :
    ∃ E : IntermediateField K L, F ≤ E ∧ (∀ i, x i ∈ E) ∧
      trdeg K E ≤
        (n + (card ι - finrank L (Submodule.span L (range v))) : ℕ) := by
  classical
  let : Module.Finite L S := Module.Finite.of_basis c
  let r := finrank L (Submodule.span L (range v))
  obtain ⟨w,hw,_,hwi⟩ := Submodule.exists_fun_fin_finrank_span_eq L (range v)
  choose j hj using hw
  have hji : Injective j := by
    intro a b h
    apply hwi.injective
    rw [← hj a,← hj b,h]
  let e := Equiv.ofInjective j hji
  let t := (range j)ᶜ
  have ht : card t = card ι - r := by
    rw [Fintype.card_compl_set,← card_congr e]
    simp only [card_fin,r]
  obtain ⟨E,hFE,hxE,hE⟩ := SliceParameters.add_parameters F n hF (fun i : t => x i)
  have hsum : (∑ a, x (j a) • v (j a)) =
      (∑ i, x i • v i) - ∑ i : t, x i • v i := by
    have he := Equiv.sum_comp e (fun a : range j => x a • v a)
    change (∑ a, x (j a) • v (j a)) = _ at he
    rw [he]
    apply eq_sub_of_add_eq
    convert Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ range j)
      (fun i => x i • v i) using 1
    congr 3
    exact Subsingleton.elim _ _
  have hpi : LinearIndependent L (fun a => v (j a)) := by
    simpa only [hj] using hwi
  have hpE : ∀ a, x (j a) ∈ E := independent_coefficients_mem E c
      (fun a => v (j a)) hpi (fun a => x (j a))
      (fun a k => hFE (hvc (j a) k)) (by
        intro k
        rw [hsum,map_sub]
        apply E.sub_mem (hFE (hx k))
        simp only [map_sum,finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]
        exact E.sum_mem (fun i _ => E.mul_mem (hxE i) (hFE (hvc i k))))
  refine ⟨E,hFE,?_,?_⟩
  · intro i
    by_cases hi : i ∈ range j
    · obtain ⟨a,rfl⟩ := hi
      exact hpE a
    · exact hxE ⟨i,hi⟩
  · simpa only [ht] using hE
end LinearParameters
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L R : Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R]
def InField (F : IntermediateField K L) (p : PlanePoly L) : Prop :=
  ∀ s, p.coeff s ∈ F
lemma inField_lift (F : IntermediateField K L) {p : PlanePoly L}
    (hp : InField F p) : ∃ p₀ : PlanePoly F, p₀.map F.val.toRingHom = p := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨s,_,rfl⟩ := mem_coeffs_iff.mp hc
  exact ⟨⟨_,hp s⟩,rfl⟩
lemma inField_of_high {F : IntermediateField K L} {p : PlanePoly L}
    {B : ℕ} (hp : ∀ s, B ≤ s.degree → p.coeff s ∈ F)
    (hlow : ∀ s : Index B, p.coeff s.val ∈ F) : InField F p := by
  intro s
  by_cases hs : s.degree < B
  · exact hlow ⟨s,hs⟩
  · exact hp s (by omega)
lemma span_low (q : PlanePoly L →ₐ[L] R) (B : ℕ) :
    Submodule.span L (range (fun s : Index B => q (monomial s.val (1 : L)))) = filtered q B := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    cases B with
    | zero => exact False.elim (Nat.not_lt_zero _ s.property)
    | succ B =>
      apply (mem_filtered_succ q B _).mpr
      refine ⟨_,(totalDegree_monomial_le _ _).trans ?_,rfl⟩
      change s.val.degree ≤ B
      have h:=s.property
      omega
  · cases B with
    | zero => exact bot_le
    | succ B =>
      intro z hz
      obtain ⟨p,hp,rfl⟩ := (mem_filtered_succ q B z).mp hz
      rw [LowPlane.expansion (B := B+1) p (by
        intro s hs
        have hc : s.degree ≤ p.totalDegree := le_totalDegree hs
        omega),map_sum]
      apply Submodule.sum_mem
      intro s _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self s))
lemma repr_polynomial_mem {ι : Type*} [Fintype ι] (F : IntermediateField K L)
    (q : PlanePoly L →ₐ[L] R) (c : Basis ι L R)
    (hmon : ∀ s i, c.repr (q (monomial s (1 : L))) i ∈ F)
    (p : PlanePoly L) (hp : InField F p) :
    ∀ i, c.repr (q p) i ∈ F := by
  classical
  intro i
  rw [p.as_sum]
  simp only [map_sum,finsetSum_apply]
  apply F.sum_mem
  intro s _
  have he : monomial s (p.coeff s) = p.coeff s • monomial s (1 : L) := by rw [smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]
  exact F.mul_mem (hp s) (hmon s i)
theorem add_vanishing_polynomial {ι : Type*} [Fintype ι]
    (F : IntermediateField K L) (n B : ℕ) (hF : trdeg K F ≤ (n : Cardinal))
    (q : PlanePoly L →ₐ[L] R) (c : Basis ι L R)
    (hmon : ∀ s i, c.repr (q (monomial s (1 : L))) i ∈ F)
    (p t : PlanePoly L) (ht : InField F t)
    (hhigh : ∀ s, B ≤ s.degree → p.coeff s = t.coeff s) (hpq : q p = 0) :
    ∃ E : IntermediateField K L, F ≤ E ∧ InField E p ∧
      trdeg K E ≤ (n + (card (Index B) - finrank L (filtered q B)) : ℕ) := by
  classical
  have he := remainder_expansion p t hhigh
  have hsum : ∑ s : Index B, (p-t).coeff s.val • q (monomial s.val 1) = -q t := by
    have hh := congrArg q he
    rw [hpq,map_add,map_sum] at hh
    simp only [map_smul] at hh
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hh.symm)
  obtain ⟨E,hFE,hxE,hE⟩ := LinearParameters.add_constrained_parameters F n hF c
    (fun s : Index B => q (monomial s.val 1)) (fun s => (p-t).coeff s.val)
    (fun s i => hmon s.val i) (by
      intro i
      rw [hsum,map_neg]
      exact F.neg_mem (repr_polynomial_mem F q c hmon t ht i))
  refine ⟨E,hFE,?_,?_⟩
  · intro s
    by_cases hs : s.degree < B
    · have hh := hxE ⟨s,hs⟩
      rw [coeff_sub] at hh
      have ht' := hFE (ht s)
      simpa only [sub_add_cancel] using E.add_mem hh ht'
    · rw [hhigh s (by omega)]
      exact hFE (ht s)
  · rwa [span_low] at hE
end CurveFamily
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L R : Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R]
lemma adjoin_polynomial (F : IntermediateField K L) (n B : ℕ)
    (hF : trdeg K F ≤ (n : Cardinal)) (p : PlanePoly L)
    (hhigh : ∀ s, B ≤ s.degree → p.coeff s ∈ F) :
    ∃ E : IntermediateField K L, F ≤ E ∧ InField E p ∧
      trdeg K E ≤ (n + card (Index B) : ℕ) := by
  obtain ⟨E,hFE,hc,hE⟩ := SliceParameters.add_parameters F n hF
    (fun s : Index B => p.coeff s.val)
  exact ⟨E,hFE,inField_of_high (fun s hs => hFE (hhigh s hs)) hc,hE⟩
lemma monomial_plane (s : Fin 2 →₀ ℕ) :
    (monomial s 1 : PlanePoly L) = X 0 ^ s 0 * X 1 ^ s 1 := by
  rw [monomial_eq,C_1,one_mul,prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two]
theorem extend_by_quotient [Infinite K] [IsAlgClosed L] [Module.Finite L R]
    (F : IntermediateField K L) (n : ℕ) (hF : trdeg K F ≤ (n : Cardinal))
    (p : PlanePoly L) (hp : p ≠ 0) (hpF : InField F p)
    (q : PlanePoly L →ₐ[L] R) (hq : Surjective q) (hpq : q p = 0)
    (c : Basis (Fin (finrank L R)) L R) (a b : Fin (finrank L R) → ℕ)
    (hc : ∀ i, c i=q (X 0 ^ a i * X 1 ^ b i)) :
    ∃ E : IntermediateField K L, F ≤ E ∧
      (∀ s i, c.repr (q (monomial s (1 : L))) i ∈ E) ∧
      trdeg K E ≤ (n + finrank L R : ℕ) := by
  obtain ⟨p₀,hp₀⟩ := inField_lift F hpF
  have hp0 : p₀ ≠ 0 := by intro hz; apply hp; rw [← hp₀,hz,map_zero]
  let : Infinite F := Infinite.of_injective (algebraMap K F) (algebraMap K F).injective
  obtain ⟨E,hE,hA,hB,hv⟩ := CurveQuotientParameters.chart_field_bound p₀ hp0 q hq
    (by change q (p₀.map F.val.toRingHom)=0; rw [hp₀,hpq]) c a b hc
  let : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).mpr
    (algebraMap F E).injective
  let : IsScalarTower K F E := of_algebraMap_eq fun _ => rfl
  refine ⟨E.restrictScalars K,?_,?_,?_⟩
  · intro x hx
    exact E.algebraMap_mem ⟨x,hx⟩
  · intro s i
    rw [monomial_plane]
    exact FinitePlaneFrames.monomial_coordinates_mem E q c hA hB hv (s 0) (s 1) i
  · change trdeg K E ≤ _
    rw [← trdeg_add_eq K F]
    exact (add_le_add hF hE).trans_eq (by simp)
end CurveFamily
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L R : Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R]
lemma filtered_rank_le (q : PlanePoly L →ₐ[L] R) (B : ℕ) :
    finrank L (filtered q B) ≤ card (Index B) := by
  rw [← span_low]
  exact finrank_range_le_card _
lemma inField_map (F : IntermediateField K L) (p : PlanePoly K) :
    InField F (p.map (algebraMap K L)) := by
  intro s
  rw [coeff_map]
  exact F.algebraMap_mem _
lemma inField_mono {F E : IntermediateField K L} (hFE : F ≤ E)
    {p : PlanePoly L} (hp : InField F p) : InField E p := fun s => hFE (hp s)
theorem add_vanishing_family {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : IntermediateField K L) (n : ℕ) (hF : trdeg K F ≤ (n : Cardinal))
    (q : PlanePoly L →ₐ[L] R) (c : Basis ι L R)
    (hmon : ∀ s i, c.repr (q (monomial s (1 : L))) i ∈ F)
    (B : κ → ℕ) (p : κ → PlanePoly L) (t : κ → PlanePoly K)
    (hhigh : ∀ i s, B i ≤ s.degree → (p i).coeff s = algebraMap K L ((t i).coeff s))
    (hpq : ∀ i, q (p i) = 0) (U : Finset κ) :
    ∃ E : IntermediateField K L, F ≤ E ∧ (∀ i ∈ U, InField E (p i)) ∧
      trdeg K E ≤ (n + ∑ i ∈ U, (card (Index (B i)) - finrank L (filtered q (B i))) : ℕ) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨F,le_rfl,by simp,by simpa using hF⟩
  | @insert i U hi ih =>
    obtain ⟨E,hFE,hpE,hE⟩ := ih
    obtain ⟨D,hED,hpD,hD⟩ := add_vanishing_polynomial E _ (B i) hE q c
      (fun s j => hFE (hmon s j)) (p i) ((t i).map (algebraMap K L)) (inField_map E _)
      (by intro s hs; rw [coeff_map]; exact hhigh i s hs) (hpq i)
    refine ⟨D,hFE.trans hED,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hpD
      · exact inField_mono hED (hpE j hj)
    · simpa only [Finset.sum_insert hi,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hD
theorem four_polynomial_bound [Infinite K] [IsAlgClosed L] [Module.Finite L R]
    (q : PlanePoly L →ₐ[L] R) (hq : Surjective q)
    (B₀ : ℕ) (B : Fin 3 → ℕ)
    (p₀ : PlanePoly L) (p : Fin 3 → PlanePoly L)
    (t₀ : PlanePoly K) (t : Fin 3 → PlanePoly K)
    (hp₀ : p₀ ≠ 0) (h₀ : ∀ s, B₀ ≤ s.degree → p₀.coeff s=algebraMap K L (t₀.coeff s))
    (h : ∀ i s, B i ≤ s.degree → (p i).coeff s=algebraMap K L ((t i).coeff s))
    (hq₀ : q p₀=0) (hqp : ∀ i, q (p i)=0)
    (hrank : ∀ i, finrank L R ≤ 2*finrank L (filtered q (B i))) :
    ∃ (E : IntermediateField K L) (n : ℕ), InField E p₀ ∧ (∀ i, InField E (p i)) ∧
      trdeg K E ≤ (n : Cardinal) ∧
      2*n + finrank L R ≤ 2*(card (Index B₀) + ∑ i, card (Index (B i))) := by
  classical
  have hbot : trdeg K (⊥ : IntermediateField K L) ≤ (0 : Cardinal) := by rw [trdeg_eq_zero]
  obtain ⟨F,_,hpF,hF⟩ := adjoin_polynomial (⊥ : IntermediateField K L) 0 B₀ hbot p₀
    (by intro s hs; rw [h₀ s hs]; exact IntermediateField.algebraMap_mem _ _)
  obtain ⟨c,a,b,hc⟩ := FinitePlaneFrames.exists_monomial_basis q hq
  obtain ⟨D,hFD,hmon,hD⟩ := extend_by_quotient F _ hF p₀ hp₀ hpF q hq hq₀ c a b hc
  obtain ⟨E,hDE,hpE,hE⟩ := add_vanishing_family D _ hD q c hmon B p t h hqp univ
  refine ⟨E,_,inField_mono (hFD.trans hDE) hpF,(fun i => hpE i (mem_univ i)),hE,?_⟩
  let N := fun i => card (Index (B i))
  let r := fun i => finrank L (filtered q (B i))
  have hle (i) : r i ≤ N i := filtered_rank_le q (B i)
  have he : ∑ i, (N i-r i) + ∑ i, r i = ∑ i, N i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (hle i)
  have hh : 3*finrank L R ≤ 2*∑ i, r i := by
    have hs := Finset.sum_le_sum (s := univ) (fun i _ => hrank i)
    simpa only [Finset.sum_const,card_univ,card_fin,smul_eq_mul,← mul_sum] using hs
  change 2*(0+card (Index B₀)+finrank L R+∑ i, (N i-r i))+finrank L R ≤ 2*(card (Index B₀)+∑ i, N i)
  omega
end CurveFamily
namespace FrobeniusPlane
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP L 2]
lemma derivation_square {M : Type*} [AddCommGroup M] [Module K M]
    [Module L M] [IsScalarTower K L M] (D : Derivation K L M) (a : L) :
    D (a^2) = 0 := by
  rw [D.leibniz_pow,← Nat.cast_smul_eq_nsmul L]
  simp only [CharP.cast_eq_zero L 2,zero_smul]
omit [CharP L 2] in
lemma derivation_zero_of_field_generators {M : Type*} [AddCommGroup M] [Module K M]
    [Module L M] [IsScalarTower K L M] (D : Derivation K L M)
    (s : Set L) (hs : IntermediateField.adjoin K s = ⊤) (hD : ∀ x ∈ s, D x = 0) : D = 0 := by
  let F : IntermediateField K L :=
    { carrier := {x | D x = 0}
      zero_mem' := map_zero D
      one_mem' := D.map_one_eq_zero, add_mem' := by
        intro x y hx hy
        change D x = 0 at hx
        change D y = 0 at hy
        change D (x+y) = 0
        rw [map_add,hx,hy,add_zero]
      mul_mem' := by
        intro x y hx hy
        change D x = 0 at hx
        change D y = 0 at hy
        change D (x*y) = 0
        rw [D.leibniz,hx,hy,smul_zero,smul_zero,add_zero]
      inv_mem' := by
        intro x hx
        change D x = 0 at hx
        change D x⁻¹ = 0
        rw [D.leibniz_inv,hx,smul_zero]
      algebraMap_mem' := fun r => D.map_algebraMap r }
  have hF : IntermediateField.adjoin K s ≤ F := IntermediateField.adjoin_le_iff.mpr hD
  rw [hs] at hF
  ext x
  exact hF (show x ∈ (⊤ : IntermediateField K L) from trivial)
theorem finite_of_square_coordinate_equations (x : Fin 2 → L)
    (hgen : IntermediateField.adjoin K (range x) = ⊤)
    (b c d : L) (hd : d ≠ 0)
    (hb : b^2+x 1*d^2=0) (hc : c^2+x 0*d^2=0) : Module.Finite K L := by
  classical
  let D := KaehlerDifferential.D K L
  have hx (i : Fin 2) : D (x i) = 0 := by
    have h (v a : L) (he : a^2+v*d^2=0) : D v = 0 := by
      have hh := congrArg D he
      simp only [map_add,D.leibniz,derivation_square,smul_zero,zero_add,map_zero] at hh
      exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 hd)
    fin_cases i
    · exact h _ _ hc
    · exact h _ _ hb
  have hD : D = 0 := derivation_zero_of_field_generators D _ hgen (by
    rintro _ ⟨i,rfl⟩; exact hx i)
  have hbot : (⊤ : Submodule L (KaehlerDifferential K L)) ≤ ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation,Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    change D a = 0
    rw [hD]; rfl
  let : Algebra.FormallyUnramified K L := ⟨(subsingleton_iff_forall_eq 0).mpr (fun a => hbot trivial)⟩
  let : Algebra.EssFiniteType K L := fg_top_iff.mp
    ⟨univ.image x,by simpa using hgen⟩
  exact Algebra.FormallyUnramified.finite_of_free K L
end FrobeniusPlane
namespace FrobeniusPlane
open MvPolynomial
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [CharP L 2]
theorem node_coordinates_algebraic (x : Fin 2 → L)
    (b c d : PlanePoly K) (hd : aeval x d ≠ 0)
    (hb : (aeval x b)^2+x 1*(aeval x d)^2=0)
    (hc : (aeval x c)^2+x 0*(aeval x d)^2=0) : ∀ i, IsAlgebraic K (x i) := by
  let E := IntermediateField.adjoin K (range x)
  let y : Fin 2 → E := fun i => ⟨x i,IntermediateField.subset_adjoin K _ (mem_range_self i)⟩
  have hgen : IntermediateField.adjoin K (range y) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [adjoin_map,← range_comp,← AlgHom.fieldRange_eq_map,
      fieldRange_val]
    rfl
  let : CharP E 2 := (algebraMap E L).charP (algebraMap E L).injective 2
  have he (p : PlanePoly K) : E.val.toRingHom (aeval y p) = aeval x p := by
    change E.val (aeval y p) = _
    rw [← AlgHom.comp_apply]
    congr 1
    ext i
    simp [y]
  have hy (i) : E.val.toRingHom (y i) = x i := rfl
  let : Module.Finite K E := finite_of_square_coordinate_equations y hgen
    (aeval y b) (aeval y c) (aeval y d) (by intro hz; apply hd; rw [← he d,hz,map_zero])
    (by apply E.val.injective; simpa only [map_add,map_mul,map_pow,AlgHom.coe_toRingHom,he,hy,map_zero] using hb)
    (by apply E.val.injective; simpa only [map_add,map_mul,map_pow,AlgHom.coe_toRingHom,he,hy,map_zero] using hc)
  intro i
  exact (IsAlgebraic.of_finite K (y i)).algHom E.val
end FrobeniusPlane
end

section
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L R : Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R]
theorem add_evaluated_polynomial {ι : Type*} [Fintype ι]
    (F : IntermediateField K L) (n B : ℕ) (hF : trdeg K F ≤ (n : Cardinal))
    (q : PlanePoly L →ₐ[L] R) (c : Basis ι L R)
    (hmon : ∀ s i, c.repr (q (monomial s (1 : L))) i ∈ F)
    (p t : PlanePoly L) (ht : InField F t)
    (hhigh : ∀ s, B ≤ s.degree → p.coeff s = t.coeff s)
    (hpq : ∀ i, c.repr (q p) i ∈ F) :
    ∃ E : IntermediateField K L, F ≤ E ∧ InField E p ∧
      trdeg K E ≤ (n + (card (Index B) - finrank L (filtered q B)) : ℕ) := by
  classical
  have he := remainder_expansion p t hhigh
  have hsum : ∑ s : Index B, (p-t).coeff s.val • q (monomial s.val 1) = q p-q t := by
    have hh := congrArg q he
    rw [map_add,map_sum] at hh
    simp only [map_smul] at hh
    exact eq_sub_of_add_eq (by simpa only [add_comm] using hh.symm)
  obtain ⟨E,hFE,hxE,hE⟩ := LinearParameters.add_constrained_parameters F n hF c
    (fun s : Index B => q (monomial s.val 1)) (fun s => (p-t).coeff s.val)
    (fun s i => hmon s.val i) (by
      intro i
      rw [hsum,map_sub]
      exact F.sub_mem (hpq i) (repr_polynomial_mem F q c hmon t ht i))
  refine ⟨E,hFE,?_,?_⟩
  · intro s
    by_cases hs : s.degree < B
    · have hh := hxE ⟨s,hs⟩
      rw [coeff_sub] at hh
      simpa only [sub_add_cancel] using E.add_mem hh (hFE (ht s))
    · rw [hhigh s (by omega)]
      exact hFE (ht s)
  · rwa [span_low] at hE
lemma evaluated_mem (F : IntermediateField K L) {p : PlanePoly L}
    (hp : InField F p) {x : Fin 2 → L} (hx : ∀ i, x i ∈ F) : eval x p ∈ F :=
  eval_mem (fun s _ => hp s) hx
lemma add_algebraic_closure (F : IntermediateField K L) (n : ℕ)
    (hF : trdeg K F ≤ (n : Cardinal)) :
    let E := (algebraicClosure F L).restrictScalars K
    F ≤ E ∧ trdeg K E ≤ (n : Cardinal) := by
  let E := algebraicClosure F L
  let : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).mpr
    (algebraMap F E).injective
  let : IsScalarTower K F E := of_algebraMap_eq fun _ => rfl
  refine ⟨fun x hx => E.algebraMap_mem ⟨x,hx⟩,?_⟩
  change trdeg K E ≤ _
  rw [← trdeg_add_eq K F,trdeg_eq_zero (R := F),add_zero]
  exact hF
lemma node_values_mem [CharP L 2] (F : IntermediateField K L)
    (a b c d : PlanePoly L) (hbF : InField F b) (hcF : InField F c)
    (hdF : InField F d) (x : Fin 2 → L) (hd : eval x d ≠ 0)
    (hb : (eval x b)^2+x 1*(eval x d)^2=0)
    (hc : (eval x c)^2+x 0*(eval x d)^2=0)
    (ha : (eval x a)^2+x 0*(eval x b)^2+x 1*(eval x c)^2+x 0*x 1*(eval x d)^2=0) :
    (∀ i, x i ∈ algebraicClosure F L) ∧ eval x a ∈ algebraicClosure F L := by
  obtain ⟨b₀,hb₀⟩ := inField_lift F hbF
  obtain ⟨c₀,hc₀⟩ := inField_lift F hcF
  obtain ⟨d₀,hd₀⟩ := inField_lift F hdF
  have he (p : PlanePoly F) : aeval x p = eval x (p.map F.val.toRingHom) := by
    rw [eval_map]
    rfl
  have hx := FrobeniusPlane.node_coordinates_algebraic x b₀ c₀ d₀
    (by simpa only [he,hd₀] using hd) (by simpa only [he,hb₀,hd₀] using hb)
    (by simpa only [he,hc₀,hd₀] using hc)
  have hx' : ∀ i, x i ∈ algebraicClosure F L := fun i => mem_algebraicClosure_iff.mpr (hx i)
  refine ⟨hx',mem_algebraicClosure_iff.mpr ?_⟩
  apply IsAlgebraic.of_pow (n := 2) (by omega)
  apply mem_algebraicClosure_iff.mp
  have hFE : F ≤ (algebraicClosure F L).restrictScalars K := fun z hz =>
    (algebraicClosure F L).algebraMap_mem ⟨z,hz⟩
  have hb' := evaluated_mem ((algebraicClosure F L).restrictScalars K) (inField_mono hFE hbF) hx'
  have hc' := evaluated_mem ((algebraicClosure F L).restrictScalars K) (inField_mono hFE hcF) hx'
  have hd' := evaluated_mem ((algebraicClosure F L).restrictScalars K) (inField_mono hFE hdF) hx'
  have heq : (eval x a)^2 = -(x 0*(eval x b)^2+x 1*(eval x c)^2+x 0*x 1*(eval x d)^2) := by
    linear_combination ha
  rw [heq]
  exact neg_mem (add_mem (add_mem (mul_mem (hx' 0) (pow_mem hb' 2))
    (mul_mem (hx' 1) (pow_mem hc' 2))) (mul_mem (mul_mem (hx' 0) (hx' 1)) (pow_mem hd' 2)))
end CurveFamily
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
theorem adjoin_polynomial_family {κ : Type*} [Fintype κ]
    (F : IntermediateField K L) (n : ℕ) (hF : trdeg K F ≤ (n : Cardinal))
    (B : κ → ℕ) (p : κ → PlanePoly L) (t : κ → PlanePoly K)
    (hhigh : ∀ i s, B i ≤ s.degree → (p i).coeff s=algebraMap K L ((t i).coeff s))
    (U : Finset κ) :
    ∃ E : IntermediateField K L, F ≤ E ∧ (∀ i ∈ U, InField E (p i)) ∧
      trdeg K E ≤ (n+∑ i ∈ U, card (Index (B i)) : ℕ) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨F,le_rfl,by simp,by simpa using hF⟩
  | @insert i U hi ih =>
    obtain ⟨D,hFD,hpD,hD⟩ := ih
    obtain ⟨E,hDE,hpE,hE⟩ := adjoin_polynomial D _ (B i) hD (p i) (by
      intro s hs; rw [hhigh i s hs]; exact D.algebraMap_mem ((t i).coeff s))
    refine ⟨E,hFD.trans hDE,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hpE
      · exact inField_mono hDE (hpD j hj)
    · simpa only [Finset.sum_insert hi,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hE
def pointEvaluation {ι : Type*} (x : ι → Fin 2 → L) :
    PlanePoly L →ₐ[L] (ι → L) := AlgHom.pi (fun i => aeval (x i))
lemma pointEvaluation_apply {ι : Type*} (x : ι → Fin 2 → L)
    (p : PlanePoly L) (i : ι) : pointEvaluation x p i = eval (x i) p := by
  simp [pointEvaluation,aeval_def]
theorem node_parameter_bound [CharP L 2] {ι : Type u} [Fintype ι]
    (x : ι → Fin 2 → L) (a b c d : PlanePoly L)
    (B₀ : ℕ) (B : Fin 3 → ℕ) (t₀ : PlanePoly K)
    (t : Fin 3 → PlanePoly K)
    (h₀ : ∀ s, B₀ ≤ s.degree → a.coeff s=algebraMap K L (t₀.coeff s))
    (h : ∀ i s, B i ≤ s.degree → (![b,c,d] i).coeff s=algebraMap K L ((t i).coeff s))
    (hd : ∀ i, eval (x i) d ≠ 0)
    (hb : ∀ i, (eval (x i) b)^2+x i 1*(eval (x i) d)^2=0)
    (hc : ∀ i, (eval (x i) c)^2+x i 0*(eval (x i) d)^2=0)
    (ha : ∀ i, (eval (x i) a)^2+x i 0*(eval (x i) b)^2+
      x i 1*(eval (x i) c)^2+x i 0*x i 1*(eval (x i) d)^2=0) :
    ∃ (E : IntermediateField K L) (n : ℕ), InField E a ∧ InField E b ∧ InField E c ∧
      InField E d ∧ trdeg K E ≤ (n : Cardinal) ∧
      n+finrank L (filtered (pointEvaluation x) B₀) ≤
        card (Index B₀)+∑ i, card (Index (B i)) := by
  classical
  have hbot : trdeg K (⊥ : IntermediateField K L) ≤ (0 : Cardinal) := by rw [trdeg_eq_zero]
  obtain ⟨F,_,hpF,hF⟩ := adjoin_polynomial_family (⊥ : IntermediateField K L) 0 hbot
    B ![b,c,d] t h univ
  simp only [mem_univ,forall_const,zero_add] at hpF hF
  let D := (algebraicClosure F L).restrictScalars K
  obtain ⟨hFD,hD⟩ := add_algebraic_closure F _ hF
  have hn := fun i => node_values_mem F a b c d (hpF 0) (hpF 1) (hpF 2)
    (x i) (hd i) (hb i) (hc i) (ha i)
  obtain ⟨E,hDE,hpE,hE⟩ := add_evaluated_polynomial D _ B₀ hD (pointEvaluation x)
    (Pi.basisFun L ι) (by
      intro s i
      rw [Pi.basisFun_repr,pointEvaluation_apply]
      apply evaluated_mem D _ (hn i).1
      intro j
      rw [coeff_monomial]
      split_ifs <;> simp)
    a (t₀.map (algebraMap K L)) (inField_map D _) (by
      intro s hs; rw [coeff_map]; exact h₀ s hs)
    (by intro i; rw [Pi.basisFun_repr,pointEvaluation_apply]; exact (hn i).2)
  refine ⟨E,_,hpE,inField_mono (hFD.trans hDE) (hpF 0),
    inField_mono (hFD.trans hDE) (hpF 1),inField_mono (hFD.trans hDE) (hpF 2),hE,?_⟩
  have hr := filtered_rank_le (pointEvaluation x) B₀
  omega
end CurveFamily
namespace FrobeniusPlane
open MvPolynomial
variable {K : Type*} [Field K] [CharP K 2]
abbrev Plane (K : Type*) [CommSemiring K] := PlanePoly K
def squareForm (a b c d : Plane K) : Plane K :=
  a^2 + X 0*b^2 + X 1*c^2 + X 0*X 1*d^2
lemma squareForm_add (a b c d a' b' c' d' : Plane K) :
    squareForm (a+a') (b+b') (c+c') (d+d') =
      squareForm a b c d + squareForm a' b' c' d' := by
  have htwo : (2 : Plane K) = 0 := CharP.cast_eq_zero _ 2
  simp only [squareForm, add_sq, htwo, zero_mul, add_zero]
  ring
omit [CharP K 2] in
lemma squareForm_mul_zero (a b c d : Plane K) :
    squareForm a b c d * X 0 = squareForm (X 0*b) a (X 0*d) c := by
  unfold squareForm
  ring
omit [CharP K 2] in
lemma squareForm_mul_one (a b c d : Plane K) :
    squareForm a b c d * X 1 = squareForm (X 1*c) (X 1*d) a b := by
  unfold squareForm
  ring
theorem exists_squareForm [PerfectRing K 2] (f : Plane K) :
    ∃ a b c d : Plane K, f = squareForm a b c d := by
  induction f using MvPolynomial.induction_on with
  | C a =>
      refine ⟨C ((frobeniusEquiv K 2).symm a),0,0,0,?_⟩
      simp only [squareForm, zero_pow (by omega : 2 ≠ 0), mul_zero, add_zero]
      rw [← map_pow, frobeniusEquiv_symm_pow_p]
  | add f g hf hg =>
      obtain ⟨a,b,c,d,rfl⟩ := hf
      obtain ⟨a',b',c',d',rfl⟩ := hg
      exact ⟨a+a',b+b',c+c',d+d',(squareForm_add ..).symm⟩
  | mul_X f i hf =>
      obtain ⟨a,b,c,d,rfl⟩ := hf
      fin_cases i
      · exact ⟨X 0*b,a,X 0*d,c,squareForm_mul_zero ..⟩
      · exact ⟨X 1*c,X 1*d,a,b,squareForm_mul_one ..⟩
lemma squareForm_partial_zero (a b c d : Plane K) :
    pderiv 0 (squareForm a b c d) = b^2 + X 1*d^2 := by
  have htwo : (2 : Plane K) = 0 := CharP.cast_eq_zero _ 2
  simp [squareForm, htwo, mul_comm]
lemma squareForm_partial_one (a b c d : Plane K) :
    pderiv 1 (squareForm a b c d) = c^2 + X 0*d^2 := by
  have htwo : (2 : Plane K) = 0 := CharP.cast_eq_zero _ 2
  simp [squareForm, htwo, mul_comm]
lemma squareForm_mixed (a b c d : Plane K) :
    pderiv 1 (pderiv 0 (squareForm a b c d)) = d^2 := by
  rw [squareForm_partial_zero]
  have htwo : (2 : Plane K) = 0 := CharP.cast_eq_zero _ 2
  simp [htwo]
theorem wild_zero_iff (a b c d : Plane K) (p : Fin 2 → K) :
    (eval p (squareForm a b c d) = 0 ∧
      eval p (pderiv 0 (squareForm a b c d)) = 0 ∧
      eval p (pderiv 1 (squareForm a b c d)) = 0 ∧
      eval p (pderiv 1 (pderiv 0 (squareForm a b c d))) = 0) ↔
    eval p a = 0 ∧ eval p b = 0 ∧ eval p c = 0 ∧ eval p d = 0 := by
  rw [squareForm_mixed, squareForm_partial_zero, squareForm_partial_one]
  simp only [map_add, map_mul, map_pow, eval_X]
  constructor
  · rintro ⟨hf,hb,hc,hd⟩
    have hd' : eval p d = 0 := (pow_eq_zero_iff (by omega : 2 ≠ 0)).mp hd
    simp only [hd', zero_pow (by omega : 2 ≠ 0), mul_zero, add_zero] at hb hc
    have hb' : eval p b = 0 := (pow_eq_zero_iff (by omega : 2 ≠ 0)).mp hb
    have hc' : eval p c = 0 := (pow_eq_zero_iff (by omega : 2 ≠ 0)).mp hc
    have ha' : eval p a = 0 := by
      apply (pow_eq_zero_iff (by omega : 2 ≠ 0)).mp
      simpa [squareForm,hb',hc',hd'] using hf
    exact ⟨ha',hb',hc',hd'⟩
  · rintro ⟨ha,hb,hc,hd⟩
    simp [squareForm,ha,hb,hc,hd]
end FrobeniusPlane
namespace FrobeniusPlane
open MvPolynomial
variable {K : Type*} [Field K] [CharP K 2]
lemma squareForm_eq_zero_iff (a b c d : Plane K) :
    squareForm a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro hf
    have hd : d = 0 := by
      have hh := congrArg (fun f : Plane K => pderiv 1 (pderiv 0 f)) hf
      rw [squareForm_mixed] at hh
      simpa using hh
    have hb : b = 0 := by
      have hh := congrArg (pderiv (0 : Fin 2)) hf
      rw [squareForm_partial_zero, hd] at hh
      simpa using hh
    have hc : c = 0 := by
      have hh := congrArg (pderiv (1 : Fin 2)) hf
      rw [squareForm_partial_one, hd] at hh
      simpa using hh
    have ha : a = 0 := by simpa [squareForm, hb, hc, hd] using hf
    exact ⟨ha,hb,hc,hd⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    simp [squareForm]
lemma squareForm_injective {a b c d a' b' c' d' : Plane K}
    (h : squareForm a b c d = squareForm a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hz : squareForm (a+a') (b+b') (c+c') (d+d') = 0 := by
    rw [squareForm_add,h]
    simpa using (CharTwo.add_self_eq_zero (squareForm a' b' c' d'))
  rcases (squareForm_eq_zero_iff ..).mp hz with ⟨ha,hb,hc,hd⟩
  exact ⟨CharTwo.add_eq_zero.mp ha, CharTwo.add_eq_zero.mp hb,
    CharTwo.add_eq_zero.mp hc, CharTwo.add_eq_zero.mp hd⟩
lemma wild_ideal_eq (a b c d : Plane K) :
    span {squareForm a b c d,
      pderiv 0 (squareForm a b c d),
      pderiv 1 (squareForm a b c d),
      pderiv 1 (pderiv 0 (squareForm a b c d))} =
    span {a^2,b^2,c^2,d^2} := by
  rw [squareForm_mixed, squareForm_partial_zero, squareForm_partial_one]
  let J : Ideal (Plane K) := span {a^2,b^2,c^2,d^2}
  let W : Ideal (Plane K) := span
    {squareForm a b c d,b^2+X 1*d^2,c^2+X 0*d^2,d^2}
  change W = J
  have ha : a^2 ∈ J := subset_span (by simp)
  have hb : b^2 ∈ J := subset_span (by simp)
  have hc : c^2 ∈ J := subset_span (by simp)
  have hd : d^2 ∈ J := subset_span (by simp)
  have hwd : d^2 ∈ W := subset_span (by simp)
  have hwb : b^2 ∈ W := by
    have hh : b^2+X 1*d^2 ∈ W := subset_span (by simp)
    exact (W.add_mem_iff_left (W.mul_mem_left _ hwd)).mp hh
  have hwc : c^2 ∈ W := by
    have hh : c^2+X 0*d^2 ∈ W := subset_span (by simp)
    exact (W.add_mem_iff_left (W.mul_mem_left _ hwd)).mp hh
  have hwa : a^2 ∈ W := by
    have hh : squareForm a b c d ∈ W := subset_span (by simp)
    dsimp only [squareForm] at hh
    exact (W.add_mem_iff_left (W.mul_mem_left _ hwb)).mp
      ((W.add_mem_iff_left (W.mul_mem_left _ hwc)).mp
        ((W.add_mem_iff_left (W.mul_mem_left _ hwd)).mp hh))
  apply le_antisymm
  · apply span_le.mpr
    intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact J.add_mem (J.add_mem (J.add_mem ha (J.mul_mem_left _ hb))
        (J.mul_mem_left _ hc)) (J.mul_mem_left _ hd)
    · exact J.add_mem hb (J.mul_mem_left _ hd)
    · exact J.add_mem hc (J.mul_mem_left _ hd)
    · exact hd
  · apply span_le.mpr
    intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact hwa
    · exact hwb
    · exact hwc
    · exact hwd
end FrobeniusPlane
end

section
namespace FrobeniusPlane
open MvPolynomial
variable {K : Type*} [Field K] [CharP K 2]
omit [CharP K 2] in
lemma partial_degree {f : Plane K} {n : ℕ} (hf : f.totalDegree ≤ n+1) (i : Fin 2) :
    (pderiv i f).totalDegree ≤ n := by
  classical
  apply Finset.sup_le
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hp : f.coeff (m+Finsupp.single i 1) ≠ 0 := (mul_ne_zero_iff.mp hc).1
  have hd := le_totalDegree (mem_support_iff.mpr hp)
  change (m+Finsupp.single i 1).degree ≤ f.totalDegree at hd
  simp only [map_add,Finsupp.degree_single] at hd
  change m.degree ≤ n
  omega
omit [CharP K 2] in
lemma square_degree (p : Plane K) : (p^2).totalDegree = 2*p.totalDegree := by
  by_cases hp : p=0
  · simp [hp]
  · rw [pow_two,totalDegree_mul_of_isDomain hp hp]
    omega
lemma squareForm_degree_bounds {a b c d : Plane K} {n : ℕ}
    (h : (squareForm a b c d).totalDegree ≤ n+2) :
    2*a.totalDegree ≤ n+2 ∧ 2*b.totalDegree ≤ n+1 ∧
      2*c.totalDegree ≤ n+1 ∧ 2*d.totalDegree ≤ n := by
  have hx := partial_degree h 0
  have hy := partial_degree h 1
  rw [squareForm_partial_zero] at hx
  rw [squareForm_partial_one] at hy
  have hd := partial_degree (partial_degree h 0) 1
  rw [squareForm_mixed,square_degree] at hd
  have hxd : (X (0 : Fin 2)*d^2).totalDegree ≤ n+1 := by
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X,square_degree]; omega)
  have hyd : (X (1 : Fin 2)*d^2).totalDegree ≤ n+1 := by
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X,square_degree]; omega)
  have hb : 2*b.totalDegree ≤ n+1 := by
    rw [← square_degree]
    have he : b^2=(b^2+X 1*d^2)-X 1*d^2 := by ring
    rw [he]
    exact (totalDegree_sub _ _).trans (max_le hx hyd)
  have hc : 2*c.totalDegree ≤ n+1 := by
    rw [← square_degree]
    have he : c^2=(c^2+X 0*d^2)-X 0*d^2 := by ring
    rw [he]
    exact (totalDegree_sub _ _).trans (max_le hy hxd)
  have ha : 2*a.totalDegree ≤ n+2 := by
    rw [← square_degree]
    have he : a^2=squareForm a b c d-X 0*b^2-X 1*c^2-X 0*X 1*d^2 := by
      unfold squareForm; ring
    rw [he]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · apply (totalDegree_sub _ _).trans
        exact max_le h ((totalDegree_mul _ _).trans (by rw [totalDegree_X,square_degree]; omega))
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X,square_degree]; omega)
    · have he' : X (0 : Fin 2)*X 1*d^2=X 0*(X 1*d^2) := mul_assoc ..
      rw [he']
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  exact ⟨ha,hb,hc,hd⟩
omit [CharP K 2] in
lemma squareForm_degree_le {a b c d : Plane K} {n : ℕ}
    (ha : 2*a.totalDegree ≤ n) (hb : 1+2*b.totalDegree ≤ n)
    (hc : 1+2*c.totalDegree ≤ n) (hd : 2+2*d.totalDegree ≤ n) :
    (squareForm a b c d).totalDegree ≤ n := by
  unfold squareForm
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      exact max_le (by simpa only [square_degree] using ha)
        ((totalDegree_mul _ _).trans (by simpa only [totalDegree_X,square_degree] using hb))
    · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_X,square_degree] using hc)
  · have h := (totalDegree_mul (X (0 : Fin 2) : Plane K) (X 1))
    exact (totalDegree_mul _ _).trans (by simp only [totalDegree_X,square_degree] at *; omega)
omit [CharP K 2] in
lemma subtract_top_degree {p : Plane K} {n : ℕ} (hp : p.totalDegree ≤ n+1) :
    (p-homogeneousComponent (n+1) p).totalDegree ≤ n := by
  classical
  apply Finset.sup_le
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_sub,coeff_homogeneousComponent] at hc
  change m.degree ≤ n
  by_contra! hn
  by_cases he : m.degree=n+1
  · exact hc (by simp [he])
  · have hz : p.coeff m=0 := coeff_eq_zero_of_totalDegree_lt (by change p.totalDegree < m.degree; omega)
    exact hc (by simp [he,hz])
lemma squareForm_top_even {a b c d : Plane K} {r : ℕ} (hr : 2 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r) :
    homogeneousComponent (2*r) (squareForm a b c d) =
      squareForm (homogeneousComponent r a) 0 0 (homogeneousComponent (r-1) d) := by
  let A := homogeneousComponent r a
  let D := homogeneousComponent (r-1) d
  have hdeg := squareForm_degree_bounds (n := 2*r-2) (by omega :
    (squareForm a b c d).totalDegree ≤ (2*r-2)+2)
  have ha : 2*(a-A).totalDegree ≤ 2*r-1 := by
    have hh : (a-homogeneousComponent ((r-1)+1) a).totalDegree ≤ r-1 :=
      subtract_top_degree (by omega)
    have he : r-1+1=r := by omega
    rw [he] at hh
    change (a-A).totalDegree ≤ r-1 at hh
    omega
  have hd : 2+2*(d-D).totalDegree ≤ 2*r-1 := by
    have hh : (d-homogeneousComponent ((r-2)+1) d).totalDegree ≤ r-2 :=
      subtract_top_degree (by omega)
    have he : r-2+1=r-1 := by omega
    rw [he] at hh
    change (d-D).totalDegree ≤ r-2 at hh
    omega
  have hlow := squareForm_degree_le ha (by omega : 1+2*b.totalDegree ≤ 2*r-1)
    (by omega : 1+2*c.totalDegree ≤ 2*r-1) hd
  have hz : homogeneousComponent (2*r) (squareForm (a-A) b c (d-D))=0 :=
    homogeneousComponent_eq_zero _ _ (by omega)
  have htop : (squareForm A 0 0 D).IsHomogeneous (2*r) := by
    simp only [squareForm,zero_pow (by omega : 2 ≠ 0),mul_zero,add_zero]
    apply IsHomogeneous.add
    · convert (homogeneousComponent_isHomogeneous r a).pow 2 using 1; omega
    · convert ((isHomogeneous_X K (0 : Fin 2)).mul (isHomogeneous_X K 1)).mul
        ((homogeneousComponent_isHomogeneous (r-1) d).pow 2) using 1; omega
  have he : squareForm a b c d = squareForm A 0 0 D + squareForm (a-A) b c (d-D) := by
    rw [← squareForm_add]
    simp only [add_sub_cancel,zero_add]
  rw [he,map_add,homogeneousComponent_eq_self htop,hz,add_zero]
lemma squareForm_top_odd {a b c d : Plane K} {r : ℕ} (hr : 1 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r+1) :
    homogeneousComponent (2*r+1) (squareForm a b c d) =
      squareForm 0 (homogeneousComponent r b) (homogeneousComponent r c) 0 := by
  let B := homogeneousComponent r b
  let C' := homogeneousComponent r c
  have hdeg := squareForm_degree_bounds (n := 2*r-1) (by omega :
    (squareForm a b c d).totalDegree ≤ (2*r-1)+2)
  have hb : 1+2*(b-B).totalDegree ≤ 2*r := by
    have hh : (b-homogeneousComponent ((r-1)+1) b).totalDegree ≤ r-1 :=
      subtract_top_degree (by omega)
    have he : r-1+1=r := by omega
    rw [he] at hh
    change (b-B).totalDegree ≤ r-1 at hh
    omega
  have hc : 1+2*(c-C').totalDegree ≤ 2*r := by
    have hh : (c-homogeneousComponent ((r-1)+1) c).totalDegree ≤ r-1 :=
      subtract_top_degree (by omega)
    have he : r-1+1=r := by omega
    rw [he] at hh
    change (c-C').totalDegree ≤ r-1 at hh
    omega
  have hlow := squareForm_degree_le (by omega : 2*a.totalDegree ≤ 2*r) hb hc
    (by omega : 2+2*d.totalDegree ≤ 2*r)
  have hz : homogeneousComponent (2*r+1) (squareForm a (b-B) (c-C') d)=0 :=
    homogeneousComponent_eq_zero _ _ (by omega)
  have htop : (squareForm 0 B C' 0).IsHomogeneous (2*r+1) := by
    simp only [squareForm,zero_pow (by omega : 2 ≠ 0),mul_zero,add_zero,zero_add]
    apply IsHomogeneous.add
    · convert (isHomogeneous_X K (0 : Fin 2)).mul
        ((homogeneousComponent_isHomogeneous r b).pow 2) using 1; omega
    · convert (isHomogeneous_X K (1 : Fin 2)).mul
        ((homogeneousComponent_isHomogeneous r c).pow 2) using 1; omega
  have he : squareForm a b c d = squareForm 0 B C' 0 + squareForm a (b-B) (c-C') d := by
    rw [← squareForm_add]
    simp only [add_sub_cancel,zero_add]
  rw [he,map_add,homogeneousComponent_eq_self htop,hz,add_zero]
end FrobeniusPlane
namespace FrobeniusPlane
open MvPolynomial
variable {K : Type*} [Field K] [CharP K 2]
omit [CharP K 2] in
lemma homogeneous_not_unit {p : Plane K} {n : ℕ} (hp : p.IsHomogeneous n)
    (hn : 0 < n) : ¬ IsUnit p := by
  intro hu
  have hz := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  have he := hp.totalDegree hu.ne_zero
  omega
omit [CharP K 2] in
lemma squarefree_even_pair {a d : Plane K}
    (h : Squarefree (squareForm a 0 0 d)) : IsRelPrime a d := by
  intro g hga hgd
  apply h g
  simp only [squareForm,zero_pow (by omega : 2 ≠ 0),mul_zero,add_zero]
  apply dvd_add
  · simpa only [pow_two] using mul_dvd_mul hga hga
  · exact dvd_mul_of_dvd_right (by simpa only [pow_two] using mul_dvd_mul hgd hgd) _
omit [CharP K 2] in
lemma squarefree_odd_pair {b c : Plane K}
    (h : Squarefree (squareForm 0 b c 0)) : IsRelPrime b c := by
  intro g hgb hgc
  apply h g
  simp only [squareForm,zero_pow (by omega : 2 ≠ 0),mul_zero,add_zero,zero_add]
  exact dvd_add (dvd_mul_of_dvd_right (by simpa only [pow_two] using mul_dvd_mul hgb hgb) _)
    (dvd_mul_of_dvd_right (by simpa only [pow_two] using mul_dvd_mul hgc hgc) _)
lemma squarefree_even_leading {a b c d : Plane K} {r : ℕ} (hr : 2 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r)
    (hs : Squarefree (homogeneousComponent (2*r) (squareForm a b c d))) :
    homogeneousComponent r a ≠ 0 ∧ homogeneousComponent (r-1) d ≠ 0 ∧
      IsRelPrime (homogeneousComponent r a) (homogeneousComponent (r-1) d) := by
  rw [squareForm_top_even hr hf] at hs
  have hp := squarefree_even_pair hs
  have ha := homogeneous_not_unit (homogeneousComponent_isHomogeneous r a) (by omega : 0 < r)
  have hd := homogeneous_not_unit (homogeneousComponent_isHomogeneous (r-1) d) (by omega : 0 < r-1)
  refine ⟨?_,?_,hp⟩
  · intro hz
    apply hd
    exact hp (by rw [hz]; exact dvd_zero _) dvd_rfl
  · intro hz
    apply ha
    exact hp dvd_rfl (by rw [hz]; exact dvd_zero _)
lemma squarefree_odd_leading {a b c d : Plane K} {r : ℕ} (hr : 1 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r+1)
    (hs : Squarefree (homogeneousComponent (2*r+1) (squareForm a b c d))) :
    homogeneousComponent r b ≠ 0 ∧ homogeneousComponent r c ≠ 0 ∧
      IsRelPrime (homogeneousComponent r b) (homogeneousComponent r c) := by
  rw [squareForm_top_odd hr hf] at hs
  have hp := squarefree_odd_pair hs
  have hb := homogeneous_not_unit (homogeneousComponent_isHomogeneous r b) (by omega : 0 < r)
  have hc := homogeneous_not_unit (homogeneousComponent_isHomogeneous r c) (by omega : 0 < r)
  refine ⟨?_,?_,hp⟩
  · intro hz
    exact hc (hp (by rw [hz]; exact dvd_zero _) dvd_rfl)
  · intro hz
    exact hb (hp dvd_rfl (by rw [hz]; exact dvd_zero _))
end FrobeniusPlane
namespace BinaryLeading
open MvPolynomial
variable {K : Type*} [Field K]
def linear (t : K) : PlanePoly K := X 1+C t*X 0
lemma linear_irreducible (t : K) : Irreducible (linear t) := by
  have h := irreducible_mul_X_add (1 : PlanePoly K) (C t*X 0) 1
    one_ne_zero (by simp) (by
      intro hh
      have := vars_mul (C t : PlanePoly K) (X 0) hh
      simp at this) (isRelPrime_one_left)
  simpa only [one_mul,linear] using h
lemma linear_eval (a t : K) : eval ![1,-a] (linear t) = t-a := by
  simp [linear,sub_eq_add_neg,add_comm]
lemma linear_pair {a b : K} (hab : a ≠ b) : IsRelPrime (linear a) (linear b) := by
  apply (linear_irreducible a).isRelPrime_iff_not_dvd.mpr
  intro h
  have hh := map_dvd (eval ![1,-a]) h
  rw [linear_eval,linear_eval,sub_self,zero_dvd_iff,sub_eq_zero] at hh
  exact hab hh.symm
variable {ι : Type*} [Fintype ι]
lemma squarefree_product (t : ι → K) (ht : Injective t) :
    Squarefree (∏ i, linear (t i)) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    exact linear_pair (fun h => hij (ht h))
  · intro i _
    exact (linear_irreducible (t i)).squarefree
lemma product_partial_coprime (t : ι → K) (ht : Injective t) :
    IsRelPrime (∏ i, linear (t i)) (pderiv 1 (∏ i, linear (t i))) := by
  classical
  apply IsRelPrime.prod_left
  intro i hi
  apply (linear_irreducible (t i)).isRelPrime_iff_not_dvd.mpr
  intro hd
  let E := eval ![1,-t i]
  have hprod : (∏ j, linear (t j)) = linear (t i)*∏ j ∈ univ.erase i,linear (t j) :=
    (Finset.mul_prod_erase univ (fun j => linear (t j)) hi).symm
  have he : E (pderiv 1 (∏ j, linear (t j))) = ∏ j ∈ univ.erase i, (t j-t i) := by
    rw [hprod,pderiv_mul]
    have hdlin : pderiv 1 (linear (t i)) = 1 := by simp [linear]
    rw [hdlin,one_mul,map_add,map_mul]
    simp only [E,linear_eval,sub_self,zero_mul,add_zero,map_prod]
  have hh := map_dvd E hd
  rw [show E (linear (t i))=0 by simp [E,linear_eval],zero_dvd_iff,he] at hh
  obtain ⟨j,hj,hj0⟩ := Finset.prod_eq_zero_iff.mp hh
  have hji := (mem_erase.mp hj).1
  exact hji (ht (sub_eq_zero.mp hj0))
lemma product_nonzero (t : ι → K) : (∏ i, linear (t i)) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact (linear_irreducible _).ne_zero
lemma product_partial_nonzero [Nonempty ι] (t : ι → K) (ht : Injective t) :
    pderiv 1 (∏ i, linear (t i)) ≠ 0 := by
  intro hz
  have hunit := product_partial_coprime t ht dvd_rfl (by rw [hz]; exact dvd_zero _)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : linear (t i) ∣ ∏ j, linear (t j) := Finset.dvd_prod_of_mem _ (mem_univ i)
  exact (linear_irreducible (t i)).not_isUnit (isUnit_of_dvd_unit hi hunit)
end BinaryLeading
namespace PlaneHilbert
open MvPolynomial
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
lemma leading_vanishing_mem (q : Plane (K := K) →ₐ[K] R) {p : Plane (K := K)} {e : ℕ}
    (hp : p.totalDegree ≤ e) (hq : q p=0) : q (homogeneousComponent e p) ∈ filtered q e := by
  have hh := sub_topComponent_mem_filtered q hp
  change q p-q (homogeneousComponent e p) ∈ filtered q e at hh
  rw [hq,zero_sub] at hh
  exact (Submodule.neg_mem_iff _).mp hh
theorem finite_of_leading_pair (q : Plane (K := K) →ₐ[K] R) (hq : Surjective q)
    {p t : Plane (K := K)} {e f B : ℕ} (hp : p.totalDegree ≤ e) (ht : t.totalDegree ≤ f)
    (hqp : q p=0) (hqt : q t=0) (hp0 : homogeneousComponent e p ≠ 0)
    (ht0 : homogeneousComponent f t ≠ 0)
    (hcop : IsRelPrime (homogeneousComponent e p) (homogeneousComponent f t))
    (he : e ≤ B+1) (hf : f ≤ B+1) (hef : e+f ≤ 2*B+1) :
    Module.Finite K R ∧ finrank K R ≤ 2*finrank K (filtered q B) := by
  have hh := finite_interpolation_half q hq
    (SliceParameters.homogeneous_intWeight (homogeneousComponent_isHomogeneous e p))
    (SliceParameters.homogeneous_intWeight (homogeneousComponent_isHomogeneous f t))
    hp0 ht0 hcop (leading_vanishing_mem q hp hqp) (leading_vanishing_mem q ht hqt) he hf hef
  refine ⟨?_,hh.2⟩
  apply Module.Finite.of_surjective (filtered q (2*B)).subtype
  intro z
  exact ⟨⟨z,by rw [hh.1]; trivial⟩,rfl⟩
end PlaneHilbert
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert FrobeniusPlane
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [CharP L 2]
def halfIdeal (a b c d : Plane L) : Ideal (Plane L) := span {a,b,c,d}
omit [CharP L 2] in
lemma halfIdeal_mem (a b c d : Plane L) :
    a ∈ halfIdeal a b c d ∧ b ∈ halfIdeal a b c d ∧ c ∈ halfIdeal a b c d ∧ d ∈ halfIdeal a b c d := by
  exact ⟨subset_span (by simp),subset_span (by simp),
    subset_span (by simp),subset_span (by simp)⟩
lemma halfIdeal_even_finite {a b c d : Plane L} {r : ℕ} (hr : 2 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r)
    (hs : Squarefree (homogeneousComponent (2*r) (squareForm a b c d))) :
    let q := Ideal.Quotient.mkₐ L (halfIdeal a b c d)
    Module.Finite L (Plane L ⧸ halfIdeal a b c d) ∧
      finrank L (Plane L ⧸ halfIdeal a b c d) ≤ 2*finrank L (filtered q r) := by
  let q := Ideal.Quotient.mkₐ L (halfIdeal a b c d)
  have hm := halfIdeal_mem a b c d
  have hdeg := squareForm_degree_bounds (n := 2*r-2) (by simpa [show 2*r-2+2=2*r by omega] using hf)
  obtain ⟨ha0,hd0,hcop⟩ := squarefree_even_leading hr hf hs
  exact finite_of_leading_pair q Ideal.Quotient.mk_surjective
    (show a.totalDegree ≤ r by omega) (show d.totalDegree ≤ r-1 by omega)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm.1) (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.2)
    ha0 hd0 hcop (by omega) (by omega) (by omega)
lemma halfIdeal_odd_finite {a b c d : Plane L} {r : ℕ} (hr : 1 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r+1)
    (hs : Squarefree (homogeneousComponent (2*r+1) (squareForm a b c d))) :
    let q := Ideal.Quotient.mkₐ L (halfIdeal a b c d)
    Module.Finite L (Plane L ⧸ halfIdeal a b c d) ∧
      finrank L (Plane L ⧸ halfIdeal a b c d) ≤ 2*finrank L (filtered q r) := by
  let q := Ideal.Quotient.mkₐ L (halfIdeal a b c d)
  have hm := halfIdeal_mem a b c d
  have hdeg := squareForm_degree_bounds (n := 2*r-1) (by simpa [show 2*r-1+2=2*r+1 by omega] using hf)
  obtain ⟨hb0,hc0,hcop⟩ := squarefree_odd_leading hr hf hs
  exact finite_of_leading_pair q Ideal.Quotient.mk_surjective
    (show b.totalDegree ≤ r by omega) (show c.totalDegree ≤ r by omega)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.1) (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.1)
    hb0 hc0 hcop (by omega) (by omega) (by omega)
end CurveFamily
end

section
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert FrobeniusPlane
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [CharP L 2]
lemma twice_choose_two (n : ℕ) : 2*((n+1).choose 2)=n*(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith
lemma even_count (r : ℕ) :
    2*(card (Index (r-1)) + ∑ _ : Fin 3, card (Index r)) = (2*r)*(2*r+1) := by
  simp only [LowPlane.card_index,Finset.sum_const,card_univ,card_fin,smul_eq_mul]
  cases r with
  | zero => norm_num
  | succ s =>
    simp only [Nat.add_sub_cancel]
    have h1 := twice_choose_two s
    have h2 := twice_choose_two (s+1)
    nlinarith
lemma odd_count (r : ℕ) :
    2*(card (Index r) + ∑ i : Fin 3, card (Index (![r+1,r,r] i))) =
      (2*r+1)*(2*r+2) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,LowPlane.card_index]
  have h1 := twice_choose_two r
  have h2 := twice_choose_two (r+1)
  nlinarith
theorem wild_parameter_bound_even [Infinite K] [IsAlgClosed L]
    {a b c d : Plane L} {r : ℕ} (hr : 2 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r)
    (hs : Squarefree (homogeneousComponent (2*r) (squareForm a b c d)))
    (t : Fin 4 → Plane K)
    (h : ∀ i s, (![r,r,r,r-1] i) ≤ s.degree →
      (![a,b,c,d] i).coeff s=algebraMap K L ((t i).coeff s)) :
    ∃ (E : IntermediateField K L) (n : ℕ), InField E a ∧ InField E b ∧ InField E c ∧
      InField E d ∧ trdeg K E ≤ (n : Cardinal) ∧
      2*n+finrank L (Plane L ⧸ halfIdeal a b c d) ≤ (2*r)*(2*r+1) := by
  classical
  let q := Ideal.Quotient.mkₐ L (halfIdeal a b c d)
  obtain ⟨hfinite,hrank⟩ := halfIdeal_even_finite hr hf hs
  let := hfinite
  have hm := halfIdeal_mem a b c d
  have hd0 : d ≠ 0 := by
    intro hz
    have hh := (squarefree_even_leading hr hf hs).2.1
    exact hh (by rw [hz,map_zero])
  obtain ⟨E,n,hdE,hpE,hE,hn⟩ := four_polynomial_bound q Ideal.Quotient.mk_surjective
    (r-1) (fun _ => r) d ![a,b,c] (t 3) ![t 0,t 1,t 2] hd0
    (h 3) (by
      intro i
      fin_cases i
      · exact h 0
      · exact h 1
      · exact h 2)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.2)
    (by intro i; fin_cases i
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.1
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.1
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.1)
    (fun _ => hrank)
  exact ⟨E,n,hpE 0,hpE 1,hpE 2,hdE,hE,(hn.trans_eq (even_count r))⟩
theorem wild_parameter_bound_odd [Infinite K] [IsAlgClosed L]
    {a b c d : Plane L} {r : ℕ} (hr : 1 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r+1)
    (hs : Squarefree (homogeneousComponent (2*r+1) (squareForm a b c d)))
    (t : Fin 4 → Plane K)
    (h : ∀ i s, (![r+1,r,r,r] i) ≤ s.degree →
      (![a,b,c,d] i).coeff s=algebraMap K L ((t i).coeff s)) :
    ∃ (E : IntermediateField K L) (n : ℕ), InField E a ∧ InField E b ∧ InField E c ∧
      InField E d ∧ trdeg K E ≤ (n : Cardinal) ∧
      2*n+finrank L (Plane L ⧸ halfIdeal a b c d) ≤ (2*r+1)*(2*r+2) := by
  classical
  let q := Ideal.Quotient.mkₐ L (halfIdeal a b c d)
  obtain ⟨hfinite,hrank⟩ := halfIdeal_odd_finite hr hf hs
  let := hfinite
  have hm := halfIdeal_mem a b c d
  have hb0 : b ≠ 0 := by
    intro hz
    have hh := (squarefree_odd_leading hr hf hs).1
    exact hh (by rw [hz,map_zero])
  obtain ⟨E,n,hbE,hpE,hE,hn⟩ := four_polynomial_bound q Ideal.Quotient.mk_surjective
    r ![r+1,r,r] b ![a,c,d] (t 1) ![t 0,t 2,t 3] hb0 (h 1)
    (by intro i; fin_cases i
        exact h 0
        exact h 2
        exact h 3)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.1)
    (by intro i; fin_cases i
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.1
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.1
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.2)
    (by intro i
        apply hrank.trans
        apply Nat.mul_le_mul_left 2
        apply Submodule.finrank_mono
        apply filtered_mono
        fin_cases i <;> simp)
  exact ⟨E,n,hpE 0,hbE,hpE 1,hpE 2,hE,(hn.trans_eq (odd_count r))⟩
end CurveFamily
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
variable {L : Type*} [Field L]
lemma pointEvaluation_surjective {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → L) (hx : Injective x) :
    Surjective (pointEvaluation x) := by
  classical
  have hp : ∀ i j : ι, i ≠ j → ∃ p : PlanePoly L,
      eval (x i) p = 1 ∧ eval (x j) p = 0 := by
    intro i j hij
    have hne : ∃ k, x i k ≠ x j k := by
      by_contra! h
      exact hij (hx (funext h))
    obtain ⟨k,hk⟩ := hne
    refine ⟨C (x i k-x j k)⁻¹*(X k-C (x j k)),?_,?_⟩
    · simp only [map_mul,map_sub,eval_C,eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hk)
    · simp
  choose p hp using hp
  let P (i : ι) := ∏ j : {j // j ≠ i}, p i j.val (Ne.symm j.property)
  have he (i j : ι) : eval (x j) (P i) = if i=j then 1 else 0 := by
    dsimp [P]
    rw [map_prod]
    split_ifs with hij
    · subst j
      exact Finset.prod_eq_one fun z _ => (hp i z.val (Ne.symm z.property)).1
    · exact prod_eq_zero (mem_univ ⟨j,Ne.symm hij⟩)
        (hp i j hij).2
  intro y
  refine ⟨∑ i, C (y i)*P i,?_⟩
  ext j
  simp only [pointEvaluation_apply,map_sum,map_mul,eval_C,he]
  simp
lemma partial_leading (p : PlanePoly L) (n : ℕ) (i : Fin 2) :
    homogeneousComponent n (pderiv i p) = pderiv i (homogeneousComponent (n+1) p) := by
  ext s
  simp only [coeff_homogeneousComponent,coeff_pderiv]
  have he : (s+Finsupp.single i 1).degree = s.degree+1 := by
    simp only [map_add,Finsupp.degree_single]
  rw [he]
  split_ifs <;> simp_all
theorem distinct_critical_point_count {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → L) (hx : Injective x)
    (f : PlanePoly L) (k R : ℕ) (hk : 1 ≤ k) (hR : k-1 ≤ 2*R)
    (hf : f.totalDegree ≤ k)
    (hlead : homogeneousComponent k f ≠ 0)
    (hpartial : pderiv 1 (homogeneousComponent k f) ≠ 0)
    (hcop : IsRelPrime (homogeneousComponent k f) (pderiv 1 (homogeneousComponent k f)))
    (hzero : ∀ i, eval (x i) f=0) (hderiv : ∀ i, eval (x i) (pderiv 1 f)=0) :
    card ι ≤ 8*finrank L (filtered (pointEvaluation x) R) := by
  let q := pointEvaluation x
  have he : homogeneousComponent (k-1) (pderiv 1 f)=pderiv 1 (homogeneousComponent k f) := by
    simpa only [Nat.sub_add_cancel hk] using partial_leading f (k-1) 1
  have hdeg : (pderiv 1 f).totalDegree ≤ k-1 :=
    FrobeniusPlane.partial_degree (by rwa [Nat.sub_add_cancel hk]) 1
  have hh := finite_of_leading_pair q (pointEvaluation_surjective x hx) hf hdeg
    (by ext i; exact hzero i) (by ext i; exact hderiv i) hlead
    (by rwa [he]) (by rwa [he]) (B := k-1) (by omega) (by omega) (by omega)
  have hrank : finrank L (filtered q (k-1)) ≤ finrank L (filtered q (2*R)) :=
    Submodule.finrank_mono (filtered_mono q hR)
  have hd := filtered_rank_double_le q R
  change card ι ≤ 8*finrank L (filtered q R)
  simpa only [Module.finrank_pi,finrank_self,Finset.sum_const,card_univ,
    smul_eq_mul,mul_one] using (hh.2.trans (by omega))
end CurveFamily
namespace FrobeniusPlane
open MvPolynomial
variable {K L : Type*} [Field K] [Field L] [CharP K 2] [CharP L 2] [Algebra K L]
omit [CharP K 2] [CharP L 2] in
lemma squareForm_map (a b c d : Plane K) :
    (squareForm a b c d).map (algebraMap K L) =
      squareForm (a.map (algebraMap K L)) (b.map (algebraMap K L))
        (c.map (algebraMap K L)) (d.map (algebraMap K L)) := by
  simp [squareForm]
omit [CharP K 2] [CharP L 2] in
lemma high_coeff_of_top {p : Plane L} {t : Plane K} {n : ℕ}
    (hp : p.totalDegree ≤ n) (ht : t.IsHomogeneous n)
    (he : homogeneousComponent n p = t.map (algebraMap K L)) :
    ∀ s, n ≤ s.degree → p.coeff s=algebraMap K L (t.coeff s) := by
  intro s hs
  by_cases hsn : s.degree=n
  · have hh := congrArg (fun polynomial : Plane L => polynomial.coeff s) he
    simpa only [coeff_homogeneousComponent,hsn,ite_true,coeff_map] using hh
  · have hz : p.coeff s=0 := coeff_eq_zero_of_totalDegree_lt (by change _ < s.degree; omega)
    rw [hz,ht.coeff_eq_zero (by exact fun h => hsn h),map_zero]
omit [CharP K 2] [CharP L 2] in
lemma high_coeff_zero {p : Plane L} {n : ℕ} (h : p.totalDegree < n) :
    ∀ s, n ≤ s.degree → p.coeff s=algebraMap K L ((0 : Plane K).coeff s) := by
  intro s hs
  rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,map_zero]
  exact coeff_eq_zero_of_totalDegree_lt (by change _ < s.degree; omega)
theorem fixed_half_forms_even [PerfectRing K 2]
    {a b c d : Plane L} {r : ℕ} (hr : 2 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r)
    (H : Plane K) (hH : H.IsHomogeneous (2*r))
    (he : homogeneousComponent (2*r) (squareForm a b c d)=H.map (algebraMap K L)) :
    ∃ t : Fin 4 → Plane K, ∀ i s, (![r,r,r,r-1] i) ≤ s.degree →
      (![a,b,c,d] i).coeff s=algebraMap K L ((t i).coeff s) := by
  obtain ⟨A,B,C,D,hrep⟩ := exists_squareForm H
  have hHdeg : (squareForm A B C D).totalDegree ≤ 2*r := by
    rw [← hrep]
    exact hH.totalDegree_le
  have htop := squareForm_top_even hr hHdeg
  rw [← hrep,homogeneousComponent_of_mem hH,ite_eq_left rfl] at htop
  rw [squareForm_top_even hr hf,htop,squareForm_map] at he
  simp only [map_zero] at he
  obtain ⟨ha,_,_,hd⟩ := squareForm_injective he
  have hdeg := squareForm_degree_bounds (n := 2*r-2)
    (by simpa only [show 2*r-2+2=2*r by omega] using hf)
  refine ⟨![homogeneousComponent r A,0,0,homogeneousComponent (r-1) D],?_⟩
  intro i
  fin_cases i <;> dsimp
  · exact high_coeff_of_top (by omega) (homogeneousComponent_isHomogeneous r A) ha
  · exact high_coeff_zero (by omega)
  · exact high_coeff_zero (by omega)
  · exact high_coeff_of_top (by omega) (homogeneousComponent_isHomogeneous (r-1) D) hd
theorem fixed_half_forms_odd [PerfectRing K 2]
    {a b c d : Plane L} {r : ℕ} (hr : 1 ≤ r)
    (hf : (squareForm a b c d).totalDegree ≤ 2*r+1)
    (H : Plane K) (hH : H.IsHomogeneous (2*r+1))
    (he : homogeneousComponent (2*r+1) (squareForm a b c d)=H.map (algebraMap K L)) :
    ∃ t : Fin 4 → Plane K, ∀ i s, (![r+1,r,r,r] i) ≤ s.degree →
      (![a,b,c,d] i).coeff s=algebraMap K L ((t i).coeff s) := by
  obtain ⟨A,B,C,D,hrep⟩ := exists_squareForm H
  have hHdeg : (squareForm A B C D).totalDegree ≤ 2*r+1 := by
    rw [← hrep]
    exact hH.totalDegree_le
  have htop := squareForm_top_odd hr hHdeg
  rw [← hrep,homogeneousComponent_of_mem hH,ite_eq_left rfl] at htop
  rw [squareForm_top_odd hr hf,htop,squareForm_map] at he
  simp only [map_zero] at he
  obtain ⟨_,hb,hc,_⟩ := squareForm_injective he
  have hdeg := squareForm_degree_bounds (n := 2*r-1)
    (by simpa only [show 2*r-1+2=2*r+1 by omega] using hf)
  refine ⟨![0,homogeneousComponent r B,homogeneousComponent r C,0],?_⟩
  intro i
  fin_cases i <;> dsimp
  · exact high_coeff_zero (by omega)
  · exact high_coeff_of_top (by omega) (homogeneousComponent_isHomogeneous r B) hb
  · exact high_coeff_of_top (by omega) (homogeneousComponent_isHomogeneous r C) hc
  · exact high_coeff_zero (by omega)
end FrobeniusPlane
namespace IdealColength
open Module
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
theorem quotient_product_length (I B : Ideal R) (z : R) :
    Module.length K (R ⧸ (I ⊔ span {z}*B)) ≤
      Module.length K (R ⧸ (I ⊔ span {z})) + Module.length K (R ⧸ B) := by
  let J := I ⊔ span {z}*B
  let H := I ⊔ span {z}
  have hJH : J ≤ H := sup_le_sup_left (Ideal.mul_le_left) I
  let g : (R ⧸ J) →ₗ[K] (R ⧸ H) := (Ideal.Quotient.factorₐ K hJH).toLinearMap
  have hg : Surjective g := Ideal.Quotient.factor_surjective hJH
  let μ : R →ₗ[K] (R ⧸ J) := (Ideal.Quotient.mkₐ K J).toLinearMap.comp (LinearMap.mulLeft K z)
  have hμ : B.restrictScalars K ≤ ker μ := by
    intro r hr
    change Ideal.Quotient.mk J (z*r) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (show span {z} * B ≤ J from le_sup_right) (Ideal.mul_mem_mul (subset_span (by simp)) hr)
  let v : (R ⧸ B) →ₗ[K] (R ⧸ J) := (B.restrictScalars K).liftQ μ hμ
  have hv : LinearMap.range v = ker g := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
      change Ideal.Quotient.mk H (z*r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show span {z} ≤ H from le_sup_right) (Ideal.mul_mem_right _ _ (subset_span (by simp))))
    · intro a ha
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
      have hr : r ∈ H := Ideal.Quotient.eq_zero_iff_mem.mp ha
      obtain ⟨i,hi,j,hj,he⟩ := Submodule.mem_sup.mp hr
      obtain ⟨s,hs⟩ := Ideal.mem_span_singleton'.mp hj
      refine ⟨Ideal.Quotient.mk B s,?_⟩
      change Ideal.Quotient.mk J (z*s) = Ideal.Quotient.mk J r
      rw [← he,← hs,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ((show I ≤ J from le_sup_left) hi),zero_add]
      congr 1
      ring
  have hlen := Module.length_eq_add_of_exact (ker g).subtype g
    (Submodule.subtype_injective _) hg (LinearMap.exact_subtype_ker_map g)
  have hb : Module.length K (ker g) ≤ Module.length K (R ⧸ B) := by
    rw [← hv]
    exact length_le_of_surjective v.rangeRestrict (by
      rintro ⟨x,y,rfl⟩
      exact ⟨y,rfl⟩)
  calc
    _ = Module.length K (ker g) + Module.length K (R ⧸ H) := hlen
    _ ≤ Module.length K (R ⧸ B) + Module.length K (R ⧸ H) := add_le_add hb le_rfl
    _ = _ := add_comm _ _
end IdealColength
namespace FrobeniusPlane
open MvPolynomial
variable {K : Type*} [Field K] [CharP K 2]
lemma square_mem_of_mem_span (s : Set (Plane K)) {p : Plane K}
    (hp : p ∈ span s) : p^2 ∈ span ((fun q : Plane K => q^2) '' s) := by
  have hs : span s ≤ Ideal.comap (frobenius (Plane K) 2)
      (span ((fun q : Plane K => q^2) '' s)) := by
    apply span_le.mpr
    intro x hx
    exact subset_span ⟨x,hx,rfl⟩
  exact hs hp
theorem frobenius_quotient_bound [PerfectRing K 2] (J H : Ideal (Plane K))
    [Module.Finite K (Plane K ⧸ J)]
    (hJ : ∀ p ∈ J, p^2 ∈ H) :
    ∃ (_ : Module.Finite K (Plane K ⧸ H)),
      finrank K (Plane K ⧸ H) ≤ 4*finrank K (Plane K ⧸ J) := by
  classical
  let b := Module.finBasis K (Plane K ⧸ J)
  let q := Ideal.Quotient.mkₐ K J
  let v := Ideal.Quotient.mkₐ K H
  let r : Fin (finrank K (Plane K ⧸ J)) → Plane K :=
    fun i => Classical.choose (Ideal.Quotient.mk_surjective (b i))
  have hr : ∀ i, q (r i) = b i := fun i => Classical.choose_spec (Ideal.Quotient.mk_surjective (b i))
  let e : Fin 4 → Plane K := ![1,X 0,X 1,X 0*X 1]
  let u : Fin 4 × Fin (finrank K (Plane K ⧸ J)) → (Plane K ⧸ H) :=
    fun i => v (e i.1 * (r i.2)^2)
  let W := Submodule.span K (range u)
  have hsquare (p : Plane K) (j : Fin 4) : v (e j*p^2) ∈ W := by
    let c := b.repr (q p)
    let t : Plane K := ∑ i, c i • r i
    have ht : q t = q p := by
      simp only [t,map_sum,map_smul,hr]
      exact b.sum_repr (q p)
    have hz : p-t ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change q (p-t) = 0
      rw [map_sub,ht,sub_self])
    have hpow : v (p^2) = v (t^2) := by
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ _ hz)
      change v ((p-t)^2) = 0 at hh
      rw [sub_pow_char,map_sub] at hh
      exact sub_eq_zero.mp hh
    have hsum : v (e j*p^2) = ∑ i, (c i)^2 • u (j,i) := by
      rw [map_mul,hpow,← map_mul]
      simp only [t,sum_pow_char,mul_sum,map_sum,smul_pow,mul_smul_comm,map_smul,u]
    rw [hsum]
    exact W.sum_mem (fun i _ => W.smul_mem _ (Submodule.subset_span ⟨(j,i),rfl⟩))
  have htop : W = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,b,c,d,rfl⟩ := exists_squareForm p
    change v (squareForm a b c d) ∈ W
    simp only [squareForm,map_add]
    exact W.add_mem (W.add_mem (W.add_mem (by simpa [e] using hsquare a 0)
      (by simpa [e] using hsquare b 1)) (by simpa [e] using hsquare c 2))
      (by simpa [e] using hsquare d 3)
  have hfg : (⊤ : Submodule K (Plane K ⧸ H)).FG := by
    rw [← htop]
    exact Submodule.fg_span (finite_range u)
  let hfinite : Module.Finite K (Plane K ⧸ H) := Module.Finite.of_fg_top hfg
  refine ⟨hfinite,?_⟩
  simpa using finrank_le_of_span_eq_top htop
end FrobeniusPlane
namespace CurveFamily
open MvPolynomial Module
variable {K : Type*} [Field K]
def zeroEvaluation (I : Ideal (PlanePoly K)) :
    (PlanePoly K ⧸ I) →ₐ[K] (zeroLocus K I → K) :=
  Ideal.Quotient.liftₐ I (pointEvaluation (fun x : zeroLocus K I => x.val)) (by
    intro p hp
    ext x
    exact (mem_zeroLocus_iff.mp x.property) p hp)
lemma zeroEvaluation_surjective (I : Ideal (PlanePoly K))
    [Fintype (zeroLocus K I)] : Surjective (zeroEvaluation I) := by
  intro z
  obtain ⟨p,hp⟩ := pointEvaluation_surjective (fun x : zeroLocus K I => x.val)
    Subtype.val_injective z
  exact ⟨Ideal.Quotient.mk I p,hp⟩
lemma finite_zeroLocus (I : Ideal (PlanePoly K))
    [Module.Finite K (PlanePoly K ⧸ I)] : Finite (zeroLocus K I) := by
  let v : zeroLocus K I → ((PlanePoly K ⧸ I) →ₐ[K] K) := fun x =>
    Ideal.Quotient.liftₐ I (aeval x.val) (mem_zeroLocus_iff.mp x.property)
  apply Finite.of_injective v
  intro x y hxy
  apply Subtype.ext
  funext i
  have h := congrArg (fun g : (PlanePoly K ⧸ I) →ₐ[K] K =>
    g (Ideal.Quotient.mk I (X i))) hxy
  simpa [v] using h
lemma zero_card_le_finrank (I : Ideal (PlanePoly K))
    [Module.Finite K (PlanePoly K ⧸ I)] [Fintype (zeroLocus K I)] :
    card (zeroLocus K I) ≤ finrank K (PlanePoly K ⧸ I) := by
  simpa only [Module.finrank_pi, finrank_self, Finset.sum_const, card_univ,
    smul_eq_mul,mul_one] using
    LinearMap.finrank_le_finrank_of_surjective (f := (zeroEvaluation I).toLinearMap)
      (zeroEvaluation_surjective I)
lemma radical_length_eq_zero_card [IsAlgClosed K] (I : Ideal (PlanePoly K))
    [Fintype (zeroLocus K I)] :
    Module.length K (PlanePoly K ⧸ I.radical) = card (zeroLocus K I) := by
  let g : PlanePoly K →ₐ[K] (zeroLocus K I → K) :=
    pointEvaluation (fun x : zeroLocus K I => x.val)
  have hg : Surjective g := pointEvaluation_surjective _ Subtype.val_injective
  have hker : RingHom.ker g = I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I]
    ext p
    simp only [RingHom.mem_ker]
    constructor
    · intro hp x hx
      have hh := congrFun hp ⟨x,hx⟩
      exact hh
    · intro hp
      ext x
      exact hp x.val x.property
  let e := Ideal.quotientEquivAlgOfEq K hker.symm
  let e' := Ideal.quotientKerAlgEquivOfSurjective hg
  rw [(e.trans e').toLinearEquiv.length_eq]
  simp [length_eq_finrank]
end CurveFamily
end

section
namespace CurveFamily
open MvPolynomial Module FrobeniusPlane
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2]
def singularIdeal (f : Plane K) : Ideal (Plane K) :=
  span {f,pderiv 0 f,pderiv 1 f}
omit [CharP K 2] in
lemma singular_zero_iff (f : Plane K) (x : Fin 2 → K) :
    x ∈ zeroLocus K (singularIdeal f) ↔
      eval x f=0 ∧ eval x (pderiv 0 f)=0 ∧ eval x (pderiv 1 f)=0 := by
  change singularIdeal f ≤ RingHom.ker (aeval x) ↔ _
  rw [singularIdeal,span_le]
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  rfl
lemma singular_add_square_eq (a b c d : Plane K) :
    singularIdeal (squareForm a b c d) ⊔ span {d^2} = span {a^2,b^2,c^2,d^2} := by
  rw [← wild_ideal_eq, squareForm_mixed,singularIdeal,← Ideal.span_union]
  congr 1
  ext p
  simp only [Set.mem_union,mem_insert_iff,mem_singleton_iff]
  tauto
lemma singular_wild_card_le (a b c d : Plane K)
    [Fintype (zeroLocus K (singularIdeal (squareForm a b c d)))]
    [Module.Finite K (Plane K ⧸ halfIdeal a b c d)] :
    card {x : zeroLocus K (singularIdeal (squareForm a b c d)) // eval x.val d=0} ≤
      finrank K (Plane K ⧸ halfIdeal a b c d) := by
  classical
  let := finite_zeroLocus (halfIdeal a b c d)
  let := Fintype.ofFinite (zeroLocus K (halfIdeal a b c d))
  let v : {x : zeroLocus K (singularIdeal (squareForm a b c d)) // eval x.val d=0} →
      zeroLocus K (halfIdeal a b c d) := fun x => ⟨x.val.val,by
    have h := (singular_zero_iff _ _).mp x.val.property
    have h' := (wild_zero_iff a b c d x.val.val).mp
      ⟨h.1,h.2.1,h.2.2,by rw [squareForm_mixed,map_pow,x.property]; simp⟩
    change halfIdeal a b c d ≤ RingHom.ker (aeval x.val.val)
    rw [halfIdeal,span_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact h'⟩
  have hv : Injective v := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : zeroLocus K (halfIdeal a b c d) => z.val) hxy
  exact (Fintype.card_le_of_injective v hv).trans (zero_card_le_finrank _)
lemma singular_point_card_le (a b c d : Plane K)
    [Fintype (zeroLocus K (singularIdeal (squareForm a b c d)))]
    [Module.Finite K (Plane K ⧸ halfIdeal a b c d)] :
    card (zeroLocus K (singularIdeal (squareForm a b c d))) ≤
      finrank K (Plane K ⧸ halfIdeal a b c d) +
        card {x : zeroLocus K (singularIdeal (squareForm a b c d)) // eval x.val d≠0} := by
  classical
  have h := singular_wild_card_le a b c d
  have he := card_congr (Equiv.sumCompl
    (fun x : zeroLocus K (singularIdeal (squareForm a b c d)) => eval x.val d=0))
  rw [card_sum] at he
  simp only [ne_eq] at *
  omega
theorem singular_enlarged_length [IsAlgClosed K] [PerfectRing K 2]
    (a b c d : Plane K)
    [Fintype (zeroLocus K (singularIdeal (squareForm a b c d)))]
    [Module.Finite K (Plane K ⧸ halfIdeal a b c d)] :
    let I := singularIdeal (squareForm a b c d)
    Module.length K (Plane K ⧸ (I ⊔ span {d^2}*I.radical)) ≤
      (5*finrank K (Plane K ⧸ halfIdeal a b c d) +
        card {x : zeroLocus K I // eval x.val d≠0} : ℕ) := by
  intro I
  have hF := frobenius_quotient_bound (halfIdeal a b c d) (I ⊔ span {d^2}) (by
    intro p hp
    rw [singular_add_square_eq]
    simpa only [image_insert_eq,image_singleton] using
      square_mem_of_mem_span {a,b,c,d} hp)
  obtain ⟨hfinite,hbound⟩ := hF
  let := hfinite
  have hrad := radical_length_eq_zero_card I
  have hpoint := singular_point_card_le a b c d
  calc
    _ ≤ Module.length K (Plane K ⧸ (I ⊔ span {d^2})) +
        Module.length K (Plane K ⧸ I.radical) :=
      IdealColength.quotient_product_length I I.radical (d^2)
    _ = (finrank K (Plane K ⧸ (I ⊔ span {d^2})) +
        card (zeroLocus K I) : ℕ) := by rw [length_eq_finrank,hrad]; simp
    _ ≤ _ := by exact_mod_cast (show finrank K (Plane K ⧸ (I ⊔ span {d^2})) +
        card (zeroLocus K I) ≤ _ by
          dsimp [I] at *
          omega)
end CurveFamily
namespace PlaneBivariate
open Polynomial MvPolynomial
variable (K : Type*) [Field K]
def toBivariate : PlanePoly K →ₐ[K] K[X][X] :=
  aeval ![Polynomial.C Polynomial.X,Polynomial.X]
def fromBivariate : K[X][X] →ₐ[K] PlanePoly K :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (X 0)) (X 1) (fun _ => Commute.all _ _)
@[simp] lemma to_zero : toBivariate K (X 0)=Polynomial.C Polynomial.X := by simp [toBivariate]
@[simp] lemma to_one : toBivariate K (X 1)=Polynomial.X := by simp [toBivariate]
@[simp] lemma from_X : fromBivariate K Polynomial.X=X 1 := by simp [fromBivariate]
@[simp] lemma from_C_X : fromBivariate K (Polynomial.C Polynomial.X)=X 0 := by simp [fromBivariate]
lemma from_to : (fromBivariate K).comp (toBivariate K) = AlgHom.id K _ := by
  ext i
  fin_cases i <;> simp
lemma to_from : (toBivariate K).comp (fromBivariate K) = AlgHom.id K _ := by
  apply Polynomial.algHom_ext'
  · apply Polynomial.algHom_ext
    simp
  · simp
def equiv : PlanePoly K ≃ₐ[K] K[X][X] :=
  AlgEquiv.ofAlgHom (toBivariate K) (fromBivariate K) (to_from K) (from_to K)
lemma derivative_to (p : PlanePoly K) :
    Polynomial.derivative (toBivariate K p) = toBivariate K (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.derivative_mul,pderiv_mul,map_add,map_mul]
    fin_cases i <;> simp [hp]
lemma map_to {L : Type*} [Field L] [Algebra K L] (p : PlanePoly K) :
    toBivariate L (p.map (algebraMap K L)) =
      (toBivariate K p).map (Polynomial.mapRingHom (algebraMap K L)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,Polynomial.map_mul,MvPolynomial.map_X,hp]
    fin_cases i <;> simp
end PlaneBivariate
namespace PlaneScaling
open Polynomial MvPolynomial
variable {K σ : Type*} [Field K]
def scale : MvPolynomial σ K →ₐ[K] (MvPolynomial σ K)[X] :=
  MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i)*Polynomial.X)
lemma scale_monomial (s : σ →₀ ℕ) (c : K) :
    scale (MvPolynomial.monomial s c) =
      Polynomial.monomial s.degree (MvPolynomial.monomial s c) := by
  classical
  simp only [scale,MvPolynomial.aeval_def,MvPolynomial.eval₂_monomial,
    mul_pow,Finsupp.prod,prod_mul_distrib,← map_pow,← map_prod,
    Finset.prod_pow_eq_pow_sum,← Polynomial.C_mul_X_pow_eq_monomial]
  change Polynomial.C (MvPolynomial.C c) * (Polynomial.C _ * Polynomial.X ^ s.degree) = _
  rw [← mul_assoc,← map_mul]
  simp only [MvPolynomial.monomial_eq,Finsupp.prod]
lemma coeff_scale (p : MvPolynomial σ K) (n : ℕ) :
    (scale p).coeff n = homogeneousComponent n p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [scale_monomial,Polynomial.coeff_monomial]
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    by_cases h : s.degree = n
    · simp [h]
    · simp [h,Ne.symm h]
  | add p q hp hq => simp only [map_add,Polynomial.coeff_add,hp,hq]
lemma degree_le_of_scale (p : MvPolynomial σ K) (n : ℕ)
    (h : (scale p).natDegree ≤ n) : p.totalDegree ≤ n := by
  classical
  apply Finset.sup_le
  intro s hs
  change s.degree ≤ n
  by_contra hn
  have hz : homogeneousComponent s.degree p=0 := by
    rw [← coeff_scale]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have he := congrArg (fun polynomial : MvPolynomial σ K => polynomial.coeff s) hz
  simp only [coeff_homogeneousComponent,ite_true,AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at he
  exact (MvPolynomial.mem_support_iff.mp hs) he
end PlaneScaling
namespace Conductor
open Polynomial Module
variable {K S : Type*} [Field K] [CommRing S] [IsDomain S]
  [IsPrincipalIdealRing S] [Algebra K S]
theorem normalization_length_le_ideal (f : S[X]) (hf : f.Monic)
    (hsep : (f.map (algebraMap S (FractionRing S))).Separable) (J : Ideal S[X])
    (hJ : ∀ z ∈ J, ∀ t : AdjoinRoot (f.map (algebraMap S (FractionRing S))), IsIntegral S t →
      ∃ q : S[X], AdjoinRoot.mk _ (q.map (algebraMap S (FractionRing S))) =
        AdjoinRoot.mk _ (z.map (algebraMap S (FractionRing S)))*t) :
    let R := integralClosure S (AdjoinRoot (f.map (algebraMap S (FractionRing S))))
    Module.length K (R ⧸ LinearMap.range
      (normalizationInclusion (Q := FractionRing S) f hf).toLinearMap) ≤ Module.length K (S[X] ⧸ J) := by
  let R := integralClosure S (AdjoinRoot (f.map (algebraMap S (FractionRing S))))
  let := (normalizationInclusion (Q := FractionRing S) f hf).toRingHom.toAlgebra
  let c := (algebraConductor (AdjoinRoot f) R).restrictScalars S
  let g : S[X] →ₗ[K] (AdjoinRoot f ⧸ c) :=
    (c.mkQ.restrictScalars K).comp ((mkₐ f).toLinearMap.restrictScalars K)
  have hg : Surjective g := c.mkQ_surjective.comp AdjoinRoot.mk_surjective
  have hker : J.restrictScalars K ≤ g.ker := by
    intro z hz
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change AdjoinRoot.mk f z ∈ algebraConductor (AdjoinRoot f) R
    intro t
    obtain ⟨q,hq⟩ := hJ z hz t.val t.property
    refine ⟨AdjoinRoot.mk f q,?_⟩
    apply Subtype.ext
    change genericBaseChange (Q := FractionRing S) f (AdjoinRoot.mk f q) =
      genericBaseChange (Q := FractionRing S) f (AdjoinRoot.mk f z)*t.val
    simpa only [genericBaseChange_mk] using hq
  let v := (J.restrictScalars K).liftQ g hker
  have hv : Surjective v := by
    intro y
    obtain ⟨z,hz⟩ := hg y
    exact ⟨Ideal.Quotient.mk J z,hz⟩
  obtain ⟨e⟩ := exists_normalization_conductor_cokernel_equiv hf hsep
  calc
    _ = Module.length K (AdjoinRoot f ⧸ c) := (e.restrictScalars K).length_eq.symm
    _ ≤ Module.length K (S[X] ⧸ J) := length_le_of_surjective v hv
theorem normalization_length_le_enlarged [CharP S 2]
    (δ : Derivation K S S) (x : S) (hx : δ x = 1)
    (hres : ∀ (P : Ideal S) [P.IsMaximal], IsAlgClosed P.ResidueField)
    (f a b c d : S[X]) (hf : f.Monic)
    (hsep : (f.map (algebraMap S (FractionRing S))).Separable)
    (hsq : f=a^2+C x*b^2+X*c^2+C x*X*d^2)
    (hder : f.derivative=c^2+C x*d^2) :
    let R := integralClosure S (AdjoinRoot (f.map (algebraMap S (FractionRing S))))
    Module.length K (R ⧸ LinearMap.range
      (normalizationInclusion (Q := FractionRing S) f hf).toLinearMap) ≤
      Module.length K (S[X] ⧸ ReducedBranchConductor.enlargedGradientIdeal f b c d x) := by
  apply normalization_length_le_ideal f hf hsep
  intro z hz t ht
  exact ReducedBranchConductor.reduced_global_realization δ x hx hres f a b c d hf hsep
    hsq hder z hz t ht
end Conductor
namespace Conductor
open Polynomial MvPolynomial Module
open FrobeniusPlane CurveFamily PlaneBivariate
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2]
omit [CharP K 2] in
lemma equiv_ring_apply (p : Plane K) : (equiv K).toRingHom p = toBivariate K p := rfl
lemma map_singularIdeal (a b c d : Plane K) :
    (singularIdeal (squareForm a b c d)).map (equiv K).toRingHom =
      ReducedBranchConductor.gradientIdeal (toBivariate K (squareForm a b c d))
        (toBivariate K b) (toBivariate K c) (toBivariate K d) Polynomial.X := by
  rw [singularIdeal,map_span]
  simp only [squareForm_partial_zero,squareForm_partial_one,
    image_insert_eq,image_singleton,equiv_ring_apply,map_add,map_mul,map_pow,to_zero,to_one,
    ReducedBranchConductor.gradientIdeal]
lemma map_enlargedIdeal (a b c d : Plane K) :
    (singularIdeal (squareForm a b c d) ⊔ span {d^2}*
      (singularIdeal (squareForm a b c d)).radical).map (equiv K).toRingHom =
      ReducedBranchConductor.enlargedGradientIdeal (toBivariate K (squareForm a b c d))
        (toBivariate K b) (toBivariate K c) (toBivariate K d) Polynomial.X := by
  rw [Ideal.map_sup,Ideal.map_mul,Ideal.map_radical_of_surjective
      (show Surjective (equiv K).toRingHom from (equiv K).surjective)
      (by rw [(RingHom.injective_iff_ker_eq_bot (equiv K).toRingHom).mp (equiv K).injective]; exact bot_le),
    map_singularIdeal,ReducedBranchConductor.enlargedGradientIdeal,map_span]
  simp only [image_singleton,map_pow,equiv_ring_apply]
theorem normalization_length_le_half [IsAlgClosed K] [PerfectRing K 2]
    (a b c d : Plane K)
    (hf : (toBivariate K (squareForm a b c d)).Monic)
    (hsep : ((toBivariate K (squareForm a b c d)).map
      (algebraMap K[X] (FractionRing K[X]))).Separable)
    [Fintype (zeroLocus K (singularIdeal (squareForm a b c d)))]
    [Module.Finite K (Plane K ⧸ halfIdeal a b c d)] :
    let f := toBivariate K (squareForm a b c d)
    let R := integralClosure K[X] (AdjoinRoot (f.map (algebraMap K[X] (FractionRing K[X]))))
    Module.length K (R ⧸ LinearMap.range
      (normalizationInclusion (Q := FractionRing K[X]) f hf).toLinearMap) ≤
      (5*finrank K (Plane K ⧸ halfIdeal a b c d) +
        card {x : zeroLocus K (singularIdeal (squareForm a b c d)) // eval x.val d≠0} : ℕ) := by
  let f := toBivariate K (squareForm a b c d)
  let I := singularIdeal (squareForm a b c d)
  let J := I ⊔ span {d^2}*I.radical
  let e := Ideal.quotientEquivAlg (R₁ := K) J
    (ReducedBranchConductor.enlargedGradientIdeal f (toBivariate K b) (toBivariate K c)
      (toBivariate K d) Polynomial.X) (equiv K) (map_enlargedIdeal a b c d).symm
  have hu := normalization_length_le_enlarged (Polynomial.derivative' : Derivation K K[X] K[X]) Polynomial.X
    (by simp) (ReducedBranchConductor.polynomial_residue_algClosed (K := K))
    f (toBivariate K a) (toBivariate K b) (toBivariate K c) (toBivariate K d) hf hsep
    (by simp [f,squareForm]) (by
      rw [derivative_to,squareForm_partial_one]
      simp)
  exact hu.trans (e.toLinearEquiv.length_eq.symm.le.trans (singular_enlarged_length a b c d))
end Conductor
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert FrobeniusPlane
open scoped Classical
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
lemma inField_squareForm (E : IntermediateField K L) {a b c d : Plane L}
    (ha : InField E a) (hb : InField E b) (hc : InField E c) (hd : InField E d) :
    InField E (squareForm a b c d) := by
  obtain ⟨a₀,rfl⟩ := inField_lift E ha
  obtain ⟨b₀,rfl⟩ := inField_lift E hb
  obtain ⟨c₀,rfl⟩ := inField_lift E hc
  obtain ⟨d₀,rfl⟩ := inField_lift E hd
  intro s
  have he : squareForm (MvPolynomial.map E.val.toRingHom a₀) (MvPolynomial.map E.val.toRingHom b₀)
      (MvPolynomial.map E.val.toRingHom c₀) (MvPolynomial.map E.val.toRingHom d₀) =
      (squareForm a₀ b₀ c₀ d₀).map E.val.toRingHom := by simp [squareForm]
  rw [he,coeff_map]
  exact ((squareForm a₀ b₀ c₀ d₀).coeff s).property
lemma singular_finite (f : Plane L) {k : ℕ} (hk : 1 ≤ k)
    (hf : f.totalDegree ≤ k) (hlead : homogeneousComponent k f ≠ 0)
    (hpartial : pderiv 1 (homogeneousComponent k f) ≠ 0)
    (hcop : IsRelPrime (homogeneousComponent k f) (pderiv 1 (homogeneousComponent k f))) :
    Module.Finite L (Plane L ⧸ singularIdeal f) := by
  let q := Ideal.Quotient.mkₐ L (singularIdeal f)
  have he : homogeneousComponent (k-1) (pderiv 1 f)=pderiv 1 (homogeneousComponent k f) := by
    simpa only [Nat.sub_add_cancel hk] using partial_leading f (k-1) 1
  have hfq : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
  have hdq : q (pderiv 1 f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
  have hdeg : (pderiv 1 f).totalDegree ≤ k-1 :=
    partial_degree (by rwa [Nat.sub_add_cancel hk]) 1
  exact (finite_of_leading_pair q Ideal.Quotient.mk_surjective hf hdeg hfq hdq hlead
    (by rwa [he]) (by rwa [he]) (B := k-1) (by omega) (by omega) (by omega)).1
variable [CharP L 2]
theorem ordinary_parameter_bound {a b c d : Plane L} {k R : ℕ}
    (hk : 1 ≤ k) (hR : k-1 ≤ 2*R)
    (hf : (squareForm a b c d).totalDegree ≤ k)
    (hlead : homogeneousComponent k (squareForm a b c d) ≠ 0)
    (hpartial : pderiv 1 (homogeneousComponent k (squareForm a b c d)) ≠ 0)
    (hcop : IsRelPrime (homogeneousComponent k (squareForm a b c d))
      (pderiv 1 (homogeneousComponent k (squareForm a b c d))))
    (B : Fin 3 → ℕ) (t : Fin 4 → Plane K)
    (h₀ : ∀ s, R ≤ s.degree → a.coeff s=algebraMap K L ((t 0).coeff s))
    (h : ∀ i s, B i ≤ s.degree → (![b,c,d] i).coeff s=algebraMap K L ((t i.succ).coeff s))
    [Fintype (zeroLocus L (singularIdeal (squareForm a b c d)))] :
    ∃ (E : IntermediateField K L) (n : ℕ), InField E (squareForm a b c d) ∧
      trdeg K E ≤ (n : Cardinal) ∧
      8*n+card {x : zeroLocus L (singularIdeal (squareForm a b c d)) // eval x.val d≠0} ≤
        8*(card (Index R)+∑ i, card (Index (B i))) := by
  let ι := {x : zeroLocus L (singularIdeal (squareForm a b c d)) // eval x.val d≠0}
  let x : ι → Fin 2 → L := fun z => z.val.val
  have hx : Injective x := by
    intro z w hzw
    exact Subtype.ext (Subtype.ext hzw)
  have hsing (i : ι) := (singular_zero_iff _ _).mp i.val.property
  obtain ⟨E,n,ha,hb,hc,hd,hE,hn⟩ := node_parameter_bound x a b c d R B (t 0)
    (fun i => t i.succ) h₀ h (fun i => i.property)
    (fun i => by simpa only [squareForm_partial_zero,map_add,map_mul,map_pow,eval_X] using (hsing i).2.1)
    (fun i => by simpa only [squareForm_partial_one,map_add,map_mul,map_pow,eval_X] using (hsing i).2.2)
    (fun i => by simpa only [squareForm,map_add,map_mul,map_pow,eval_X] using (hsing i).1)
  have hcount := distinct_critical_point_count x hx (squareForm a b c d) k R hk hR hf hlead
    hpartial hcop (fun i => (hsing i).1) (fun i => (hsing i).2.2)
  refine ⟨E,n,inField_squareForm E ha hb hc hd,hE,?_⟩
  have hecard : card {z : zeroLocus L (singularIdeal (squareForm a b c d)) // eval z.val d≠0} =
      card ι := card_congr (Equiv.refl _)
  rw [hecard]
  calc
    _ ≤ 8*n+8*finrank L (filtered (pointEvaluation x) R) := Nat.add_le_add_left hcount _
    _ = 8*(n+finrank L (filtered (pointEvaluation x) R)) := by omega
    _ ≤ _ := Nat.mul_le_mul_left 8 hn
end CurveFamily
namespace CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert FrobeniusPlane
open scoped Classical
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [CharP L 2]
lemma halfIdeal_finite {a b c d : Plane L} {k : ℕ} (hk : 4 ≤ k)
    (hf : (squareForm a b c d).totalDegree ≤ k)
    (hs : Squarefree (homogeneousComponent k (squareForm a b c d))) :
    Module.Finite L (Plane L ⧸ halfIdeal a b c d) := by
  have hrep : ∃ r, k=2*r ∨ k=2*r+1 := ⟨k/2,by omega⟩
  obtain ⟨r,h|h⟩ := hrep
  · subst k
    exact (halfIdeal_even_finite (by omega) hf hs).1
  · subst k
    exact (halfIdeal_odd_finite (by omega) hf hs).1
lemma ordinary_even_count (r : ℕ) :
    2*(card (Index r)+∑ i : Fin 3, card (Index (![r,r,r-1] i))) =
      (2*r)*(2*r+1) := by
  have h := even_count r
  simp only [LowPlane.card_index,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero] at h ⊢
  omega
lemma ordinary_odd_count (r : ℕ) :
    2*(card (Index (r+1))+∑ _i : Fin 3, card (Index (r))) =
      (2*r+1)*(2*r+2) := by
  have h := odd_count r
  simp only [LowPlane.card_index,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero] at h ⊢
  omega
variable [CharP K 2] [PerfectRing K 2] [Infinite K] [IsAlgClosed L]
theorem half_curve_parameter_bound {a b c d : Plane L} {k : ℕ}
    (hk : 4 ≤ k) (hf : (squareForm a b c d).totalDegree ≤ k)
    (hs : Squarefree (homogeneousComponent k (squareForm a b c d)))
    (hlead : homogeneousComponent k (squareForm a b c d) ≠ 0)
    (hpartial : pderiv 1 (homogeneousComponent k (squareForm a b c d)) ≠ 0)
    (hcop : IsRelPrime (homogeneousComponent k (squareForm a b c d))
      (pderiv 1 (homogeneousComponent k (squareForm a b c d))))
    (H : Plane K) (hH : H.IsHomogeneous k)
    (he : homogeneousComponent k (squareForm a b c d)=H.map (algebraMap K L))
    [Fintype (zeroLocus L (singularIdeal (squareForm a b c d)))] :
    ∃ (E : IntermediateField K L) (n : ℕ), InField E (squareForm a b c d) ∧
      trdeg K E ≤ (n : Cardinal) ∧
      18*n+5*finrank L (Plane L ⧸ halfIdeal a b c d) +
        card {x : zeroLocus L (singularIdeal (squareForm a b c d)) // eval x.val d≠0} ≤
          9*(k*(k+1)) := by
  have hrep : ∃ r, k=2*r ∨ k=2*r+1 := ⟨k/2,by omega⟩
  obtain ⟨r,h|h⟩ := hrep
  · subst k
    obtain ⟨t,ht⟩ := fixed_half_forms_even (by omega) hf H hH he
    obtain ⟨E,nw,ha,hb,hc,hd,hE,hw⟩ := wild_parameter_bound_even (by omega) hf hs t ht
    obtain ⟨F,nn,hfF,hF,hn⟩ := ordinary_parameter_bound (R := r) (by omega) (by omega) hf hlead hpartial hcop
      ![r,r,r-1] t (ht 0) (by intro _i; fin_cases _i; exact ht 1; exact ht 2; exact ht 3)
    have hcount := ordinary_even_count r
    by_cases hmin : nw≤nn
    · exact ⟨E,nw,inField_squareForm E ha hb hc hd,hE,by omega⟩
    · exact ⟨F,nn,hfF,hF,by omega⟩
  · subst k
    obtain ⟨t,ht⟩ := fixed_half_forms_odd (by omega) hf H hH he
    obtain ⟨E,nw,ha,hb,hc,hd,hE,hw⟩ := wild_parameter_bound_odd (by omega) hf hs t ht
    obtain ⟨F,nn,hfF,hF,hn⟩ := ordinary_parameter_bound (R := r+1) (by omega) (by omega) hf hlead hpartial hcop
      (fun _ : Fin 3 => r) t (ht 0) (by intro _i; fin_cases _i; exact ht 1; exact ht 2; exact ht 3)
    have hcount := ordinary_odd_count r
    by_cases hmin : nw≤nn
    · exact ⟨E,nw,inField_squareForm E ha hb hc hd,hE,by
        have hsimp : 2*r+1+1=2*r+2 := by omega
        rw [hsimp]
        omega⟩
    · exact ⟨F,nn,hfF,hF,by
        have hsimp : 2*r+1+1=2*r+2 := by omega
        rw [hsimp]
        omega⟩
end CurveFamily
end

section
namespace SpectralPlane
open Polynomial MvPolynomial Matrix
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
def slope (θ : ι → K) : SquareMatrix ι (PlanePoly K) :=
  diagonal (fun i => BinaryLeading.linear (θ i))
def matrix (θ : ι → K) (A : SquareMatrix ι K) : SquareMatrix ι (PlanePoly K) :=
  slope θ + A.map MvPolynomial.C
def equation (θ : ι → K) (A : SquareMatrix ι K) : PlanePoly K :=
  (matrix θ A).det
lemma scale_C (c : K) : PlaneScaling.scale (MvPolynomial.C c : PlanePoly K) =
    Polynomial.C (MvPolynomial.C c) := by
  simp only [PlaneScaling.scale,MvPolynomial.aeval_C]
  rfl
lemma scale_linear (t : K) : PlaneScaling.scale (BinaryLeading.linear t) =
    Polynomial.C (BinaryLeading.linear t)*Polynomial.X := by
  simp [PlaneScaling.scale,BinaryLeading.linear]
  ring
omit [Fintype ι] in
lemma scale_matrix (θ : ι → K) (A : SquareMatrix ι K) :
    (matrix θ A).map PlaneScaling.scale =
      (Polynomial.X : (PlanePoly K)[X]) • (slope θ).map Polynomial.C +
        (A.map MvPolynomial.C).map Polynomial.C := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.map_apply,matrix,slope,Matrix.add_apply,
      Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,map_add,scale_linear,scale_C]
    change Polynomial.C (BinaryLeading.linear (θ i))*Polynomial.X +
      Polynomial.C (MvPolynomial.C (A i i)) =
      Polynomial.X*Polynomial.C (BinaryLeading.linear (θ i)) +
        Polynomial.C (MvPolynomial.C (A i i))
    rw [mul_comm (Polynomial.C _) Polynomial.X]
  · simp only [Matrix.map_apply,matrix,slope,Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h,Matrix.smul_apply,smul_eq_mul,map_zero,zero_add,mul_zero]
    exact scale_C _
lemma totalDegree_equation (θ : ι → K) (A : SquareMatrix ι K) :
    (equation θ A).totalDegree ≤ card ι := by
  apply PlaneScaling.degree_le_of_scale
  have hmap := RingHom.map_det PlaneScaling.scale.toRingHom (matrix θ A)
  change PlaneScaling.scale (equation θ A) = ((matrix θ A).map PlaneScaling.scale).det at hmap
  rw [hmap,scale_matrix]
  exact Polynomial.natDegree_det_X_add_C_le _ _
lemma leading_equation (θ : ι → K) (A : SquareMatrix ι K) :
    homogeneousComponent (card ι) (equation θ A) = ∏ i, BinaryLeading.linear (θ i) := by
  have hmap := RingHom.map_det PlaneScaling.scale.toRingHom (matrix θ A)
  change PlaneScaling.scale (equation θ A) = ((matrix θ A).map PlaneScaling.scale).det at hmap
  rw [← PlaneScaling.coeff_scale,hmap,scale_matrix,Polynomial.coeff_det_X_add_C_card]
  exact Matrix.det_diagonal
lemma to_charpoly (θ : ι → K) (A : SquareMatrix ι K) :
    PlaneBivariate.toBivariate K (equation θ A) =
      (-((Polynomial.X : K[X]) • (diagonal θ).map Polynomial.C +
        A.map Polynomial.C)).charpoly := by
  have hmap := RingHom.map_det (PlaneBivariate.toBivariate K).toRingHom (matrix θ A)
  change PlaneBivariate.toBivariate K (equation θ A) =
    ((matrix θ A).map (PlaneBivariate.toBivariate K)).det at hmap
  rw [hmap,Matrix.charpoly]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j
    simp [matrix,slope,BinaryLeading.linear,Matrix.charmatrix]
    ring
  · simp [matrix,slope,BinaryLeading.linear,Matrix.charmatrix,h]
omit [DecidableEq ι] in
lemma homogeneous_leading (θ : ι → K) :
    (∏ i, BinaryLeading.linear (θ i)).IsHomogeneous (card ι) := by
  classical
  simpa only [Finset.sum_const,card_univ,smul_eq_mul,mul_one] using
    MvPolynomial.IsHomogeneous.prod univ (fun i => BinaryLeading.linear (θ i))
      (fun _ : ι => 1) (fun i _ => (isHomogeneous_X K 1).add
        ((isHomogeneous_X K 0).C_mul (θ i)))
omit [DecidableEq ι] in
lemma map_leading {L : Type*} [Field L] [Algebra K L] (θ : ι → K) :
    (∏ i, BinaryLeading.linear (θ i)).map (algebraMap K L) =
      ∏ i, BinaryLeading.linear (algebraMap K L (θ i)) := by
  simp [BinaryLeading.linear]
end SpectralPlane
namespace SpectralDimension
open MvPolynomial Polynomial Matrix
open Conductor AdjugateAlgebra DeterminantFibers SpectralPlane FrobeniusPlane CurveFamily
open scoped Classical
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
lemma curveField_le_of_inField (E : IntermediateField K L) (f : Plane L)
    (hf : CurveFamily.InField E f) :
    curveCoefficientField (K := K) (PlaneBivariate.toBivariate L f) ≤ E := by
  obtain ⟨f₀,hf₀⟩ := CurveFamily.inField_lift E hf
  have hb : Bivariate.InField E (PlaneBivariate.toBivariate L f) := by
    apply (Bivariate.inField_iff_lifts E _).mpr
    refine ⟨PlaneBivariate.toBivariate E f₀,?_⟩
    rw [← hf₀]
    change (PlaneBivariate.toBivariate E f₀).map (Polynomial.mapRingHom (algebraMap E L)) =
      PlaneBivariate.toBivariate L (MvPolynomial.map (algebraMap E L) f₀)
    exact (PlaneBivariate.map_to E f₀).symm
  apply IntermediateField.adjoin_le_iff.mpr
  rintro c ⟨⟨i,j⟩,rfl⟩
  exact hb i j
lemma to_pencil_det {k : ℕ} (θ : Fin (k+1) → L)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) L) :
    PlaneBivariate.toBivariate L (SpectralPlane.equation θ A) =
      (pencilMatrix (pencilBase θ A)).det := by
  rw [SpectralPlane.to_charpoly,Matrix.charpoly]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases hij : i=j <;> simp [Matrix.charmatrix,pencilMatrix,pencilBase,Matrix.scalar_apply,hij]
  ring
variable [CharP K 2] [CharP L 2] [PerfectRing K 2] [Infinite K] [IsAlgClosed L]
theorem spectral_effective_bound {k : ℕ} (hk : 4 ≤ k+1)
    (θ : Fin (k+1) → K) (hθ : Injective θ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) L) (T : ℕ)
    (hT : (T : ℕ∞) ≤ normalizationDefect (fun i => algebraMap K L (θ i)) A) :
    ∃ n : ℕ, trdeg K (curveCoefficientField (K := K)
      (pencilMatrix (pencilBase (fun i => algebraMap K L (θ i)) A)).det) ≤ (n : Cardinal) ∧
      18*n+T ≤ 9*((k+1)*(k+2)) := by
  let θL : Fin (k+1) → L := fun i => algebraMap K L (θ i)
  have hθL : Injective θL := (algebraMap K L).injective.comp hθ
  let f := SpectralPlane.equation θL A
  obtain ⟨a,b,c,d,he⟩ := exists_squareForm f
  have hdeg : (squareForm a b c d).totalDegree ≤ k+1 := by
    rw [← he]
    simpa only [f,card_fin] using SpectralPlane.totalDegree_equation θL A
  have hlead : homogeneousComponent (k+1) (squareForm a b c d) =
      ∏ i, BinaryLeading.linear (θL i) := by
    rw [← he]
    simpa only [f,card_fin] using SpectralPlane.leading_equation θL A
  have hsf := BinaryLeading.squarefree_product θL hθL
  have hnz := BinaryLeading.product_nonzero θL
  have hpz := BinaryLeading.product_partial_nonzero θL hθL
  have hcop := BinaryLeading.product_partial_coprime θL hθL
  have hs' : Squarefree (homogeneousComponent (k+1) (squareForm a b c d)) := hlead.symm ▸ hsf
  have hn' : homogeneousComponent (k+1) (squareForm a b c d) ≠ 0 := hlead.symm ▸ hnz
  have hp' : pderiv 1 (homogeneousComponent (k+1) (squareForm a b c d)) ≠ 0 := hlead.symm ▸ hpz
  have hc' : IsRelPrime (homogeneousComponent (k+1) (squareForm a b c d))
      (pderiv 1 (homogeneousComponent (k+1) (squareForm a b c d))) := hlead.symm ▸ hcop
  let := CurveFamily.singular_finite (squareForm a b c d) (by omega) hdeg hn' hp' hc'
  let := CurveFamily.finite_zeroLocus (singularIdeal (squareForm a b c d))
  let := Fintype.ofFinite (zeroLocus L (singularIdeal (squareForm a b c d)))
  let := CurveFamily.halfIdeal_finite hk hdeg hs'
  obtain ⟨E,n,hE,htr,hnum⟩ := CurveFamily.half_curve_parameter_bound hk hdeg hs' hn' hp' hc'
    (∏ i, BinaryLeading.linear (θ i)) (by simpa only [card_fin] using SpectralPlane.homogeneous_leading θ)
    (hlead.trans (SpectralPlane.map_leading θ).symm)
  have hmon : (PlaneBivariate.toBivariate L (squareForm a b c d)).Monic := by
    rw [← he,SpectralPlane.to_charpoly]
    exact Matrix.charpoly_monic _
  have hsep : ((PlaneBivariate.toBivariate L (squareForm a b c d)).map
      (algebraMap L[X] (FractionRing L[X]))).Separable := by
    rw [← he,SpectralPlane.to_charpoly]
    exact PencilSeparability.distinct_slope_pencil_separable θL hθL A
  have hnorm := Conductor.normalization_length_le_half a b c d hmon hsep
  have hnorm' : normalizationDefect θL A ≤
      (5*finrank L (Plane L ⧸ halfIdeal a b c d) +
        card {x : zeroLocus L (singularIdeal (squareForm a b c d)) // eval x.val d≠0} : ℕ) := by
    let D (p : L[X][X]) (hp : p.Monic) : ℕ∞ :=
      let R := integralClosure L[X] (AdjoinRoot (p.map (algebraMap L[X] (FractionRing L[X]))))
      Module.length L (R ⧸ LinearMap.range
        (normalizationInclusion (Q := FractionRing L[X]) p hp).toLinearMap)
    have hD (p q : L[X][X]) (hp : p.Monic) (hq : q.Monic) (heq : p=q) :
        D p hp = D q hq := by subst q; rfl
    have hp : PlaneBivariate.toBivariate L (squareForm a b c d) =
        (-pencilBase θL A).charpoly := by rw [← he,SpectralPlane.to_charpoly]; rfl
    change D _ hmon ≤ _ at hnorm
    change D _ (Matrix.charpoly_monic _) ≤ _
    rw [← hD _ _ hmon (Matrix.charpoly_monic _) hp]
    exact hnorm
  have hTN : T ≤ 5*finrank L (Plane L ⧸ halfIdeal a b c d) +
      card {x : zeroLocus L (singularIdeal (squareForm a b c d)) // eval x.val d≠0} := by
    exact_mod_cast hT.trans hnorm'
  simp only [Nat.add_assoc,Nat.reduceAdd] at hnum
  refine ⟨n,?_,by omega⟩
  have hfE : CurveFamily.InField E f := he.symm ▸ hE
  have hle := curveField_le_of_inField E f hfE
  rw [to_pencil_det] at hle
  exact (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)).trans htr
end SpectralDimension
namespace SpectralDimension
open MvPolynomial Polynomial Matrix
open Conductor AdjugateAlgebra DeterminantFibers
universe u
lemma effective_matrix_budget {k n T : ℕ} (h : 18*n+T ≤ 9*((k+1)*(k+2))) :
    n+(k+1).choose 2 ≤ (k+1)^2-T/18 := by
  have hc : 2*((k+1).choose 2)=(k+1)*k := by
    have heven : 2 ∣ (k+1)*k := by simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_div_cancel' heven]
  have hdiv := Nat.div_mul_le_self T 18
  have hsum : n+(k+1).choose 2+T/18 ≤ (k+1)^2 := by nlinarith
  omega
theorem critical_dimension_effective {K : Type u} [Field K] [Infinite K]
    [CharP K 2] [PerfectRing K 2] {k q : ℕ} (hk : 4 ≤ k+1) (hq : 3*q ≤ k)
    (θ : Fin (k+1) → K) (hθ : Injective θ) :
    ringKrullDim (MvPolynomial (Fin (k+1) × Fin (k+1)) K ⧸ gradientIdeal K θ q) ≤
      (((k+1)^2-(q+2).choose 2/18 : ℕ) : WithBot ℕ∞) := by
  classical
  apply AlgebraicDimension.krullDim_le_of_field_images (K := K)
  intro L _ _ f
  let Ω := AlgebraicClosure L
  let : CharP Ω 2 := charP_of_injective_algebraMap (algebraMap K Ω).injective 2
  let ι : L →ₐ[K] Ω := toAlgHom K L Ω
  let f' := ι.comp f
  let g := f'.comp (Ideal.Quotient.mkₐ K (gradientIdeal K θ q))
  let A : Matrix (Fin (k+1)) (Fin (k+1)) Ω := fun a b => g (MvPolynomial.X (a,b))
  have hc := field_point_critical θ f'
  have hθΩ : Injective (fun i => algebraMap K Ω (θ i)) :=
    (algebraMap K Ω).injective.comp hθ
  have hd : ((q+2).choose 2 : ℕ∞) ≤
      normalizationDefect (fun i => algebraMap K Ω (θ i)) A :=
    Selector.gradient_forces_normalization_defect hq _ hθΩ A hc
  obtain ⟨n,hn,hnum⟩ := spectral_effective_bound hk θ hθ A ((q+2).choose 2) hd
  obtain ⟨F,hF,hAF⟩ := matrix_field_bound_over_curve θ hθ A (by omega) n hn
  have hg : g.range ≤ F.toSubalgebra := by
    apply DeterminantFiberScheme.range_le_of_variables_mem
    rintro ⟨i,j⟩
    exact hAF i j
  let h : f.range →ₐ[K] Ω := ι.comp f.range.val
  have hmem : ∀ z, h z ∈ F.toSubalgebra := by
    rintro ⟨z,x,hx⟩
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply hg
    exact ⟨p, congrArg ι hx⟩
  let hFmap := h.codRestrict F.toSubalgebra hmem
  have hinj : Injective hFmap := by
    intro x y heq
    apply Subtype.ext
    exact (FaithfulSMul.algebraMap_injective L Ω) (congrArg Subtype.val heq)
  refine ((trdeg_le_of_injective hFmap hinj).trans hF).trans ?_
  exact_mod_cast effective_matrix_budget hnum
end SpectralDimension
namespace EffectiveParameters
open Geometry.Parameters
def sectionSize (k : ℕ) : ℕ := (selectorIndex k+2).choose 2 / 18
lemma sectionSize_bounds {k : ℕ} (hk : 128 ≤ k) :
    2 ≤ sectionSize k ∧ sectionSize k ≤ k^2 := by
  let q := selectorIndex k
  let T := (q+2).choose 2
  let d := sectionSize k
  have hq : 3*q ≤ k-1 ∧ k ≤ 3*(q+1) := by
    dsimp [q,selectorIndex]
    omega
  have hq40 : 40 ≤ q := by omega
  have hT : 2*T=(q+2)*(q+1) := by
    dsimp [T]
    have heven : 2 ∣ (q+2)*(q+1) := by
      simpa [Nat.add_assoc,mul_comm] using (Nat.even_mul_succ_self (q+1)).two_dvd
    rw [Nat.choose_two_right,show q+2-1=q+1 by omega,Nat.mul_div_cancel' heven]
  have hTlarge : 36 ≤ T := by nlinarith
  have hd2 : 2 ≤ d := by dsimp [d,sectionSize]; change 2 ≤ T/18; omega
  have hTd : T < 18*(d+1) := by dsimp [T,d,sectionSize,q]; omega
  have hdT : d ≤ T := by dsimp [T,d,sectionSize,q]; omega
  have hTk : T ≤ k^2 := by
    have hh := Nat.mul_le_mul (show q+2≤k by omega) (show q+1≤k by omega)
    nlinarith
  exact ⟨hd2, hdT.trans hTk⟩
end EffectiveParameters
section
open Parameters EffectiveParameters SpectralDimension MvPolynomial
theorem exists_effective_critical_bound {K : Type} [Field K] [Infinite K]
    [CharP K 2] [PerfectRing K 2] {d : ℕ} (hd : 128 ≤ d) :
    ∃ θ : Fin d → K,
      ringKrullDim (MvPolynomial (Variables d) K ⧸
        span (range (fun i => pderiv i
          (Selector.diagonalCoefficient
            (Matrix.of fun a b => (X (a,b) : MvPolynomial (Variables d) K))
            (fun i => C (θ i)) (selectorIndex d))))) ≤
        ((d^2-sectionSize d : ℕ) : WithBot ℕ∞) := by
  classical
  cases d with
  | zero => omega
  | succ k =>
    let θ : Fin (k+1) → K := fun i => Infinite.natEmbedding K i.val
    have hθ : Injective θ := by
      intro i j hij
      exact Fin.ext ((Infinite.natEmbedding K).injective hij)
    have hq : 3*selectorIndex (k+1) ≤ k := by dsimp [selectorIndex]; omega
    exact ⟨θ,critical_dimension_effective (by omega) hq θ hθ⟩
end
end

end Geometry
end

namespace CompactSelector
open MvPolynomial

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem gate_coefficient {R : Type*} [CommRing R] (A b u w : R) :
    let x : MvPolynomial (Fin 3) R := X 0
    let y : MvPolynomial (Fin 3) R := X 1
    let z : MvPolynomial (Fin 3) R := X 2
    let h := -x-y+z
    let m : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    ((C A - 2*x) * (h+C b) * (h+C u) * (x+y+z) * (1+C w*y)).coeff m =
      -2*(A + w*b*u) := by
  classical
  dsimp only
  ring_nf
  have h2 : (2 : MvPolynomial (Fin 3) R) = C (2 : R) := (map_ofNat C 2).symm
  have h3 : (3 : MvPolynomial (Fin 3) R) = C (3 : R) := (map_ofNat C 3).symm
  have h4 : (4 : MvPolynomial (Fin 3) R) = C (4:R) := (map_ofNat C 4).symm
  have h6 : (6 : MvPolynomial (Fin 3) R) = C (6:R) := (map_ofNat C 6).symm
  simp only [h2, h3, h4, h6, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub,
    X, C_apply, monomial_pow, monomial_mul_monomial, coeff_monomial]
  have heq (x y : Fin 3 →₀ ℕ) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
    rw [Finsupp.ext_iff]
    simp [Fin.forall_fin_succ]
  simp only [heq, Finsupp.add_apply, Finsupp.zero_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [h01, h01.symm, h02, h02.symm, h12, h12.symm]
  ring

theorem doubled_budget {k : ℕ} (hk : 128 ≤ k) :
    let n := 2*k
    let q := (n-1)/3
    let d := (q+2).choose 2 / 18
    k ≤ 3*(n-2*q) ∧ k^2 ≤ 100*d+100 ∧ 4*n+2*q ≤ 11*k := by
  dsimp only
  set q := (2*k-1)/3
  have hq : 2*k ≤ 3*(q+1) := by dsimp [q]; omega
  have hq2 : 3*q ≤ 2*k-1 := by dsimp [q]; omega
  have hprod := Nat.mul_le_mul hq hq
  have hc : 2*((q+2).choose 2)=(q+2)*(q+1) := by
    have heven := (Nat.even_mul_succ_self (q+1)).two_dvd
    rw [Nat.choose_two_right,show q+2-1=q+1 by omega,Nat.mul_div_cancel']
    simpa [Nat.add_assoc,mul_comm] using heven
  have hdiv : (q+2).choose 2 < 18*(((q+2).choose 2)/18+1) := by omega
  refine ⟨by omega, ?_, by omega⟩
  nlinarith

end CompactSelector

namespace CompactSelector
open MvPolynomial
variable {I J R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]

noncomputable def blockExponent (d : I → J →₀ ℕ) : I × J →₀ ℕ :=
  ∑ i, (d i).mapDomain (fun j => (i,j))

omit [Fintype I] in
 theorem mapDomain_block_apply (d : J →₀ ℕ) (i k : I) (j : J) :
    d.mapDomain (fun j => (i,j)) (k,j) = if i = k then d j else 0 := by
  classical
  by_cases h : i = k
  · subst k
    simpa using Finsupp.mapDomain_apply_of_injective (fun a b h => congrArg Prod.snd h) d j
  · rw [ite_eq_right h]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨a, ha⟩
    exact h (congrArg Prod.fst ha)

 @[simp] theorem blockExponent_apply (d : I → J →₀ ℕ) (i : I) (j : J) :
    blockExponent d (i,j) = d i j := by
  classical
  simp only [blockExponent, Finsupp.finsetSum_apply, mapDomain_block_apply]
  simp

 theorem blockExponent_injective : Function.Injective (blockExponent (I := I) (J := J)) := by
  intro d e h
  funext i
  ext j
  simpa using congrArg (fun a : I × J →₀ ℕ => a (i,j)) h

 theorem coeff_independent_blocks (p : I → MvPolynomial J R) (d : I → J →₀ ℕ) :
    (∏ i, rename (fun j => (i,j)) (p i)).coeff (blockExponent d) =
      ∏ i, (p i).coeff (d i) := by
  classical
  have hexp (i : I) : rename (fun j => (i,j)) (p i) =
      ∑ k ∈ (p i).support, monomial (k.mapDomain (fun j => (i,j))) ((p i).coeff k) := by
    conv_lhs => rw [MvPolynomial.as_sum (p i)]
    simp only [map_sum, rename_monomial]
  simp_rw [hexp]
  rw [Finset.prod_univ_sum, coeff_sum]
  simp_rw [← monomial_sum_prod, coeff_monomial]
  change (∑ k ∈ Fintype.piFinset (fun i => (p i).support),
    if blockExponent k = blockExponent d then ∏ i, (p i).coeff (k i) else 0) = _
  simp only [blockExponent_injective.eq_iff]
  rw [Finset.sum_eq_single d]
  · simp
  · intro k _ h; simp [h]
  · intro hd
    have hnot : ¬ ∀ i, d i ∈ (p i).support := by
      simpa only [Fintype.mem_piFinset] using hd
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    simp only [mem_support_iff, not_not] at hi
    simp only [ite_true]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
end CompactSelector

namespace CompactSelector
open MvPolynomial Finset

theorem combine_ports {R I : Type*} [CommRing R] (s : Finset I) (f : I → R) (x : R) :
    ∃ h : R, ∏ i ∈ s, (1 + f i*x) = 1 + (∑ i ∈ s, f i)*x + x^2*h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s h ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨f i*(∑ j ∈ s, f j) + (1+f i*x)*t, ?_⟩
    rw [prod_insert h, sum_insert h,ht]
    ring

theorem square_port_zero {R V : Type*} [CommRing R] (v : V)
    (m : V →₀ ℕ) (hm : m v ≤ 1) (p : MvPolynomial V R) :
    ((X v)^2 * p).coeff m = 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  have hn : ¬ Finsupp.single v 2 ≤ m := by
    intro h
    have hh := h v
    simp only [Finsupp.single_eq_same] at hh
    omega
  simp [hn]

theorem port_coeff {R I V : Type*} [CommRing R] (s : Finset I)
    (v : V) (m : V →₀ ℕ) (hm : m v ≤ 1)
    (f : I → MvPolynomial V R) (p : MvPolynomial V R) :
    (p*∏ i ∈ s, (1+f i*X v)).coeff m =
      (p*(1+(∑ i ∈ s, f i)*X v)).coeff m := by
  obtain ⟨h,ht⟩ := combine_ports s f (X v)
  rw [ht, mul_add, show p * (X v^2*h) = X v^2*(p*h) by ring, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    square_port_zero v m hm, add_zero]

theorem linear_dummy_rows {R I J V : Type*} [CommRing R] [Fintype I] [Fintype J]
    (wire : J → V) (a : I → J → R) (v : I → MvPolynomial V R) (p : MvPolynomial V R)
    (m : V →₀ ℕ) (hm : ∀ j, m (wire j) ≤ 1) :
    (p * ∏ j, ∏ i, (1+C (a i j)*v i*X (wire j))).coeff m =
    (p * ∏ j, (1+(∑ i, C (a i j)*v i)*X (wire j))).coeff m := by
  classical
  suffices gen : ∀ (s : Finset J) (P : MvPolynomial V R),
      (P * ∏ j ∈ s, ∏ i, (1+C (a i j)*v i*X (wire j))).coeff m =
      (P * ∏ j ∈ s, (1+(∑ i, C (a i j)*v i)*X (wire j))).coeff m by
    exact gen univ p
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro P
    rw [prod_insert hj,prod_insert hj,← mul_assoc,ih]
    let Q := ∏ l ∈ s, (1+(∑ i, C (a i l)*v i)*X (wire l))
    let A := ∏ i, (1 + C (a i j)*v i*X (wire j))
    let B := 1 + (∑ i, C (a i j)*v i)*X (wire j)
    change ((P*A)*Q).coeff m = (P*(B*Q)).coeff m
    rw [mul_right_comm P A Q, mul_comm B Q, ← mul_assoc]
    exact port_coeff univ (wire j) m (hm j) _ (P*Q)

end CompactSelector

namespace CompactSelector
open Finset Matrix

abbrev Vertex (I D : Type*) := (I × Fin 3) ⊕ (I ⊕ D)

def H {R : Type*} [CommRing R] (i j : Fin 3) : R :=
  if i = 2 ∨ j = 2 then 1 else -1

noncomputable def compactMatrix {I D R : Type*} [DecidableEq I] [CommRing R]
    (M : Matrix I I R) (a : D → I → R) : Matrix (Vertex I D) (Vertex I D) R
  | .inl (i,r), .inl (j,c) => if i=j then H r c else 0
  | .inl (i,r), .inr (.inl j) => if i=j ∧ r=0 then 1 else 0
  | .inl (_,r), .inr (.inr _) => if r=1 then 1 else 0
  | .inr (.inl i), .inl (j,c) => if i=j ∧ c=0 then -2 else 0
  | .inr (.inl i), .inr (.inl j) => M i j
  | .inr (.inl _), .inr (.inr _) => 0
  | .inr (.inr t), .inl (j,c) => if c=1 then a t j else 0
  | .inr (.inr _), .inr _ => 0

theorem compact_map {I D R S : Type*} [DecidableEq I] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix I I R) (a : D → I → R) :
    (compactMatrix M a).map f = compactMatrix (M.map f) (fun t i => f (a t i)) := by
  ext x y
  rcases x with ⟨i,r⟩|i|t <;> rcases y with ⟨j,c⟩|j|v <;>
    simp only [Matrix.map_apply,compactMatrix,H] <;> (try split_ifs) <;> simp_all <;> norm_num

  all_goals exact map_ofNat f 2

theorem compact_main_row {I D R : Type*} [Fintype I] [Fintype D] [DecidableEq I] [CommRing R]
    (M : Matrix I I R) (a : D → I → R) (i : I) (z : Vertex I D → R) :
    ∑ v, compactMatrix M a (.inr (.inl i)) v * z v =
      (∑ j, M i j * z (.inr (.inl j))) - 2*z (.inl (i,0)) := by
  classical
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, compactMatrix, ite_and, ite_mul,
    Fin.sum_univ_succ]
  <;> ring

theorem compact_dummy_row {I D R : Type*} [Fintype I] [Fintype D] [DecidableEq I] [CommRing R]
    (M : Matrix I I R) (a : D → I → R) (t : D) (z : Vertex I D → R) :
    ∑ v, compactMatrix M a (.inr (.inr t)) v * z v =
      ∑ j, a t j * z (.inl (j,1)) := by
  classical
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,compactMatrix,Fin.sum_univ_succ]

theorem compact_internal_row {I D R : Type*} [Fintype I] [Fintype D] [DecidableEq I] [CommRing R]
    (M : Matrix I I R) (a : D → I → R) (i : I) (r : Fin 3) (z : Vertex I D → R) :
    ∑ v, compactMatrix M a (.inl (i,r)) v * z v =
      (∑ c, H r c * z (.inl (i,c))) +
      (if r=0 then z (.inr (.inl i)) else 0) +
      (if r=1 then ∑ t, z (.inr (.inr t)) else 0) := by
  classical
  have hblock : (∑ p : I × Fin 3, (if i=p.1 then H r p.2 else 0)*z (.inl p)) =
      ∑ c, H r c * z (.inl (i,c)) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ p : I × Fin 3, (if i=p.1 then H r p.2 else 0)*z (.inl p)) +
    ((∑ j : I, (if i=j ∧ r=0 then 1 else 0)*z (.inr (.inl j))) +
      ∑ t : D, (if r=1 then 1 else 0)*z (.inr (.inr t))) = _
  rw [hblock]
  fin_cases r <;> simp [ite_mul, add_assoc]

end CompactSelector

namespace CompactSelector
open MvPolynomial Finset

noncomputable def constantExponent (V : Type*) [Fintype V] (d : ℕ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => d)

@[simp] theorem constantExponent_at {V : Type*} [Fintype V] (d : ℕ) (i : V) :
    constantExponent V d i = d := rfl

theorem dummy_column {R : Type*} [CommSemiring R] (q t : ℕ) :
    ((∑ j : Fin q, X j : MvPolynomial (Fin q) R)^t).coeff (constantExponent (Fin q) 1) =
      if q=t then (q.factorial : R) else 0 := by
  classical
  let e := constantExponent (Fin q) 1
  have hs : e.support = univ := by ext j; simp [e,Finsupp.mem_support_iff]
  have hd : e.sum (fun _ n => n) = q := by simp [Finsupp.sum,hs,e]
  have hm : e.multinomial = q.factorial := by
    simp [Finsupp.multinomial, Finsupp.sum, Finsupp.prod, hs, e]
  rw [coeff_sum_X_pow_of_fintype,hd,hm]
  split_ifs <;> simp

noncomputable def inflate {R : Type*} [CommSemiring R] (q : ℕ) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2 × Fin q) R :=
  aeval fun i => ∑ j : Fin q, X (i,j)

theorem inflate_monomial {R : Type*} [CommSemiring R] (q : ℕ)
    (e : Fin 2 →₀ ℕ) (v : R) :
    ((inflate q) (monomial e v)).coeff (constantExponent (Fin 2 × Fin q) 1) =
      if e=constantExponent (Fin 2) q then (q.factorial:R)^2 * v else 0 := by
  classical
  have hx (i : Fin 2) : (∑ j : Fin q, X (i,j) : MvPolynomial _ R)^e i =
      rename (fun j => (i,j)) ((∑ j : Fin q, X j)^e i) := by simp
  have he : constantExponent (Fin 2 × Fin q) 1 =
      blockExponent (fun _ : Fin 2 => constantExponent (Fin q) 1) := by ext p; rcases p with ⟨i,j⟩; simp
  rw [inflate, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), he]
  change (C v * _).coeff _ = _
  rw [coeff_C_mul]
  simp_rw [hx]
  rw [coeff_independent_blocks]
  simp_rw [dummy_column]
  by_cases h : e=constantExponent (Fin 2) q
  · subst e
    simp [mul_comm, pow_two]
  · rw [if_neg h]
    have hex : ∃ i, q ≠ e i := by
      by_contra! ha
      exact h (Finsupp.ext fun i => (ha i).symm)
    obtain ⟨i,hi⟩ := hex
    rw [prod_eq_zero (mem_univ i) (if_neg hi), mul_zero]

theorem inflate_coeff {R : Type*} [CommSemiring R] (q : ℕ) (p : MvPolynomial (Fin 2) R) :
    ((inflate q) p).coeff (constantExponent (Fin 2 × Fin q) 1) =
      (q.factorial:R)^2 * p.coeff (constantExponent (Fin 2) q) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e v =>
    rw [inflate_monomial,coeff_monomial]
    split_ifs <;> simp_all
  | add p s ih jh =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, ih,jh]

noncomputable def scaleTwo {R : Type*} [CommSemiring R] (u : R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval fun i => C u * X i

theorem scaleTwo_monomial {R : Type*} [CommSemiring R] (u v : R) (e : Fin 2 →₀ ℕ) :
    (scaleTwo u) (monomial e v) = monomial e (v*u^(e 0+e 1)) := by
  rw [scaleTwo, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ, mul_pow, map_mul, map_pow, pow_add]
  <;> ring

theorem scaleTwo_coeff {R : Type*} [CommSemiring R] (u : R) (q : ℕ)
    (p : MvPolynomial (Fin 2) R) :
    ((scaleTwo u) p).coeff (constantExponent (Fin 2) q) =
      u^(2*q) * p.coeff (constantExponent (Fin 2) q) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e v =>
    rw [scaleTwo_monomial,coeff_monomial,coeff_monomial]
    split_ifs with h
    · subst e
      rw [constantExponent_at,constantExponent_at,two_mul,mul_comm v]
    · simp
  | add p s ih jh =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, ih,jh]

end CompactSelector

namespace CompactSelector
open MvPolynomial Finset

noncomputable def localProduct {R : Type*} [CommRing R] (A b u w : R) :
    MvPolynomial (Fin 3) R :=
  let x := X (0:Fin 3)
  let y := X (1:Fin 3)
  let z := X (2:Fin 3)
  let h := -x-y+z
  (C A - 2*x)*(h+C b)*(h+C u)*(x+y+z)*(1+C w*y)

noncomputable def localIndex : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

theorem free_internal_ports {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (A b w : I → R) (u : R) :
    (∏ i, rename (fun j : Fin 3 => (i,j)) (localProduct (A i) (b i) u (w i))).coeff
      (blockExponent (fun _ : I => localIndex)) =
        (-2:R)^Fintype.card I * ∏ i, (A i + w i*b i*u) := by
  rw [coeff_independent_blocks]
  have h (i : I) : (localProduct (A i) (b i) u (w i)).coeff localIndex =
      -2*(A i+w i*b i*u) := gate_coefficient (A i) (b i) u (w i)
  simp_rw [h]
  rw [prod_mul_distrib,prod_const,card_univ]

end CompactSelector

namespace CompactSelector
open MvPolynomial Finset
section
variable {A B R : Type*} [CommSemiring R]
 theorem coeff_commAlgEquiv (p : MvPolynomial A (MvPolynomial B R))
    (d : A →₀ ℕ) (e : B →₀ ℕ) :
    ((commAlgEquiv R A B p).coeff e).coeff d = (p.coeff d).coeff e := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp,hq]
  | monomial f r =>
    induction r using MvPolynomial.induction_on' with
    | add r s hr hs => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hr,hs]
    | monomial g x =>
      have h : commAlgEquiv R A B (monomial f (monomial g x)) =
          monomial g (monomial f x) := by
        exact AddMonoidAlgebra.commAlgEquiv_single_single ..
      rw [h]
      by_cases hf : f=d <;> by_cases hg : g=e <;> simp [coeff_monomial, hf,hg]
end

theorem swap_map_C {A D R : Type*} [CommSemiring R] (p : MvPolynomial A R) :
    commAlgEquiv R A D (map C p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q ih jh => simp [ih,jh]
  | mul_X p i ih => simp [ih]

theorem mark_rows {J D V R : Type*} [Fintype D] [DecidableEq D] [Fintype J] [CommRing R]
    (v : J → V) (a : D → J → R) (P : MvPolynomial V R) (m : V →₀ ℕ)
    (hm : ∀ j, m (v j) ≤ 1) :
    (P * ∏ t, ∑ j, C (a t j)*X (v j)).coeff m =
      (((map C P) * ∏ j, (1 + C (∑ t, C (a t j)*X t : MvPolynomial D R)*X (v j))).coeff m).coeff
        (constantExponent D 1) := by
  classical
  let E := MvPolynomial D R
  let raw : MvPolynomial V E := map C P * ∏ j, ∏ t,
    (1+C (C (a t j)*X t : E)*X (v j))
  have swap : commAlgEquiv R V D raw =
      C P * ∏ t, ∏ j, (1+C (C (a t j)*X (v j))*X t) := by
    dsimp [raw]
    rw [map_mul,swap_map_C]
    congr 1
    simp only [map_prod, map_add,map_one,map_mul,commAlgEquiv_C,commAlgEquiv_X,
      map_C,map_X]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro t _
    apply Finset.prod_congr rfl
    intro j _
    dsimp [E] at *
    simp [commAlgEquiv_C_X, commAlgEquiv_C, mul_assoc,mul_comm,mul_left_comm]
  have ht : (commAlgEquiv R V D raw).coeff (constantExponent D 1) =
      P * ∏ t, ∑ j, C (a t j)*X (v j) := by
    rw [swap,coeff_C_mul]
    congr 1
    exact Geometry.Selector.coeff_row_edge_product _
  rw [← ht, coeff_commAlgEquiv]
  apply congrArg (fun z : E => z.coeff (constantExponent D 1))
  dsimp [raw]
  have h := linear_dummy_rows v (fun t j => (C (a t j) : E))
    (fun t => (C (X t : E) : MvPolynomial V E)) (map C P) m hm
  simpa only [map_sum,map_mul,mul_assoc] using h

end CompactSelector

namespace CompactSelector
open MvPolynomial Finset
def colorWeight {I R : Type*} [CommRing R] (θ : I → R) (q : ℕ)
    (t : Fin 2 × Fin q) (i : I) : R := if t.1=0 then 1 else θ i

theorem color_sum {I R : Type*} [CommRing R] (θ : I → R) (q : ℕ) (i : I) :
    (∑ t, C (colorWeight θ q t i)*X t) =
      inflate q (X (0 : Fin 2)+C (θ i)*X 1) := by
  classical
  simp only [Fintype.sum_prod_type,colorWeight,Fin.sum_univ_succ,Fin.succ_zero_eq_one,
    Fin.sum_univ_zero,add_zero,ite_true,C_1,one_mul]
  simp [inflate, Finset.mul_sum]

theorem colored_product {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (A b θ : I → R) (u : R) (q : ℕ) :
    ((∏ i, rename (fun j : Fin 3 => (i,j)) (localProduct (A i) (b i) u 0)) *
     ∏ t, ∑ i, C (colorWeight θ q t i)*X (i,(1 : Fin 3))).coeff
        (blockExponent (fun _ : I => localIndex)) =
      (-2:R)^Fintype.card I * (q.factorial:R)^2 *
        (∏ i, (C (A i)+(X (0 : Fin 2)+C (θ i)*X 1)*C (b i)*C u)).coeff (constantExponent (Fin 2) q) := by
  classical
  let D := Fin 2 × Fin q
  let W (i : I) : MvPolynomial D R := ∑ t, C (colorWeight θ q t i)*X t
  let m := blockExponent (fun _ : I => localIndex)
  have hm (i : I) : m (i,1) ≤ 1 := by simp [m,localIndex]
  rw [mark_rows (v := fun i : I => (i,(1 : Fin 3))) _ _ _ hm]
  have regroup :
      (map C (∏ i, rename (fun j : Fin 3 => (i,j)) (localProduct (A i) (b i) u 0)) *
      ∏ i, (1+C (W i)*X (i,(1:Fin 3)))) =
      ∏ i, rename (fun j : Fin 3 => (i,j))
        (localProduct (C (A i)) (C (b i)) (C u) (W i)) := by
    rw [map_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [localProduct,map_mul,map_add,map_sub,map_zero,map_one,rename_C,rename_X,
      map_C,map_X,map_ofNat,map_neg,zero_mul,add_zero,mul_one]
  change ((_ * ∏ i, (1+C (W i)*X (i,(1:Fin 3)))).coeff m).coeff _ = _
  rw [regroup, free_internal_ports]
  let T : MvPolynomial (Fin 2) R := ∏ i, (C (A i)+(X (0 : Fin 2)+C (θ i)*X 1)*C (b i)*C u)
  have prod_eq : (∏ i, (C (A i) + W i*C (b i)*C u)) = inflate q T := by
    dsimp [T]
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    rw [show W i = inflate q (X (0 : Fin 2)+C (θ i)*X 1) from color_sum θ q i]
    simp [inflate]
  rw [prod_eq]
  have hs : ((-2:MvPolynomial D R)^Fintype.card I) = C ((-2:R)^Fintype.card I) := by
    simp only [map_pow,map_neg,map_ofNat]
  rw [hs,coeff_C_mul,inflate_coeff,mul_assoc]

end CompactSelector

namespace CompactSelector
open MvPolynomial Finset
open Geometry.Selector

noncomputable def rowForm {I R : Type*} [Fintype I] [CommRing R] (M : Matrix I I R) (i : I) :
    MvPolynomial I R := ∑ j, C (M i j)*X j

theorem main_columns {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (M : Matrix I I R) (θ : I → R) (u : R) (q : ℕ) :
    ((∏ i, (C (rowForm M i) + (X (0:Fin 2) + C (C (θ i))*X 1)*C (X i)*C (C u))).coeff
      (constantExponent (Fin 2) q)).coeff (constantExponent I 1) =
      u^(2*q) * diagonalCoefficient M θ q := by
  classical
  let W : Matrix I I (MvPolynomial (Fin 2) R) := M.map C +
    Matrix.diagonal (fun i => X (0:Fin 2)+C (θ i)*X 1)
  let T : MvPolynomial (Fin 2) (MvPolynomial I R) :=
    ∏ i, (C (rowForm M i)+(X 0+C (C (θ i))*X 1)*C (X i)*C (C u))
  have swap : commAlgEquiv R (Fin 2) I T =
      ∏ i, ∑ j, C (((W.map (scaleTwo u)) i j))*X j := by
    rw [show T = _ from rfl,map_prod]
    apply prod_congr rfl
    intro i _
    rw [show (∑ j, C ((W.map (scaleTwo u)) i j)*X j) =
        (∑ j, C (C (M i j))*X j) + C (scaleTwo u (X 0 + C (θ i)*X 1))*X i from by
      simp only [W,Matrix.map_apply,Matrix.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      congr 1
      · simp [scaleTwo]
      · simp only [Matrix.diagonal_apply,apply_ite,map_zero,ite_mul,zero_mul]
        simp [add_mul]]
    simp [rowForm,scaleTwo,commAlgEquiv_C]
    <;> ring
  change (T.coeff _).coeff _ = _
  rw [← coeff_commAlgEquiv,swap]
  change ((∏ i, ∑ j, C ((W.map (scaleTwo u)) i j)*X j).coeff (allOnes I)).coeff _ = _
  rw [row_product_permanent]
  have hp : (W.map (scaleTwo u)).permanent = scaleTwo u W.permanent := by
    simp [Matrix.permanent]
  rw [hp,scaleTwo_coeff]
  rfl

end CompactSelector

namespace CompactSelector
open MvPolynomial Finset
open Geometry.Selector
variable {I D R : Type*} [CommRing R]

abbrev ColumnCoeffs (I D R : Type*) [CommRing R] := MvPolynomial I (MvPolynomial D R)
abbrev ColumnRing (I D R : Type*) [CommRing R] := MvPolynomial (I × Fin 3) (ColumnCoeffs I D R)

noncomputable def splitColumns :
    MvPolynomial (Vertex I D) R →+* ColumnRing I D R :=
  (map (sumRingEquiv R I D).toRingHom).comp (sumRingEquiv R (I × Fin 3) (I ⊕ D)).toRingHom

noncomputable def entryMap : R →+* ColumnRing I D R := C.comp (C.comp C)

noncomputable def columnVariable : Vertex I D → ColumnRing I D R
  | .inl a => X a
  | .inr (.inl j) => C (X j)
  | .inr (.inr t) => C (C (X t))

theorem split_constant (s : R) : splitColumns (I:=I) (D:=D) (C s) = entryMap s := by
  simp [splitColumns,entryMap,sumRingEquiv_C]

theorem split_variable (j : Vertex I D) :
    splitColumns (R:=R) (X j) = columnVariable j := by
  rcases j with a|i|t <;> simp [splitColumns,columnVariable,sumRingEquiv_X_inl,sumRingEquiv_X_inr]

theorem split_coefficients [Fintype I] [Fintype D] [DecidableEq I]
    (p : MvPolynomial (Vertex I D) R) :
    p.coeff (allOnes (Vertex I D)) =
      ((((splitColumns p).coeff (blockExponent (fun _ : I => localIndex))).coeff
        (constantExponent I 1)).coeff (constantExponent D 1)) := by
  classical
  let e := blockExponent fun _ : I => localIndex
  let m := constantExponent I 1
  let d := constantExponent D 1
  have exps : allOnes (Vertex I D) = e.sumElim (m.sumElim d) := by
    ext j
    rcases j with ⟨i,r⟩|i|t
    · change 1 = e (i,r)
      rw [show e (i,r) = localIndex r from blockExponent_apply _ _ _]
      fin_cases r <;> norm_num [localIndex,Finsupp.single_apply]
    · rfl
    · rfl
  rw [exps,coeff_nested,coeff_nested]
  simp only [splitColumns,RingHom.comp_apply,coeff_map]
  rfl

theorem split_row_product [Fintype I] [Fintype D] [DecidableEq I]
    (M : Matrix I I R) (a : D → I → R) :
    splitColumns (∏ i, ∑ j, C (compactMatrix M a i j)*X j) =
      ∏ i, ∑ j, compactMatrix (M.map (entryMap (I:=I) (D:=D)))
          (fun t j => entryMap (a t j)) i j * columnVariable j := by
  classical
  simp only [map_prod,map_sum,map_mul,split_constant,split_variable]
  have h := compact_map (S:=ColumnRing I D R) (entryMap (I:=I) (D:=D) (R:=R)) M a
  apply prod_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact congrArg (fun z => z*columnVariable j) (congrFun (congrFun h i) j)

end CompactSelector

namespace CompactSelector
open MvPolynomial Finset
variable {I D R : Type*} [Fintype I] [Fintype D] [DecidableEq I] [CommRing R]

noncomputable def dummySum (D R : Type*) [Fintype D] [CommRing R] : MvPolynomial D R := ∑ t, X t

theorem physical_rows (M : Matrix I I R) (a : D → I → R) :
    splitColumns (∏ i, ∑ j, C (compactMatrix M a i j)*X j) =
      (∏ i, rename (fun j : Fin 3 => (i,j))
        (localProduct (rowForm (M.map (C : R →+* MvPolynomial D R)) i)
          (X i) (C (dummySum D R)) 0)) *
      ∏ t, ∑ i, C (C (C (a t i))) * X (i,(1:Fin 3)) := by
  classical
  rw [split_row_product,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp_rw [compact_internal_row,compact_main_row,compact_dummy_row]
  rw [← mul_assoc]
  congr 1
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.prod_univ_zero,Fin.sum_univ_zero,add_zero,
    mul_one,Fin.succ_zero_eq_one,Fin.isValue,columnVariable,H,localProduct,
    rename_C,rename_X,map_zero,map_add,map_neg,map_sub,map_mul,map_ofNat,map_one,
    entryMap,RingHom.comp_apply,Matrix.map_apply,rowForm,dummySum,map_sum,zero_mul,mul_one]
  norm_num
  ring

end CompactSelector

namespace CompactSelector
open MvPolynomial Finset
open Geometry.Selector
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem dummy_sum_coefficient (q : ℕ) :
    ((dummySum (Fin 2 × Fin q) R)^(2*q)).coeff (constantExponent (Fin 2 × Fin q) 1) =
      ((2*q).factorial : R) := by
  classical
  let D := Fin 2 × Fin q
  let e := constantExponent D 1
  have hs : e.support = univ := by ext j; simp [e,Finsupp.mem_support_iff]
  have hc : Fintype.card D = 2*q := by simp [D]
  have hd : e.sum (fun _ n => n) = 2*q := by simp [Finsupp.sum,hs,e,hc]
  have hm : e.multinomial = (2*q).factorial := by
    simp [Finsupp.multinomial,Finsupp.sum,Finsupp.prod,hs,e,hc]
  rw [dummySum,coeff_sum_X_pow_of_fintype,hd,hm]
  simp

def projectionScalar (R : Type*) [CommRing R] (n q : ℕ) : R :=
  (-2:R)^n * (q.factorial:R)^2 * ((2*q).factorial:R)

theorem compact_projection (M : Matrix I I R) (θ : I → R) (q : ℕ) :
    (compactMatrix M (colorWeight θ q)).permanent =
      projectionScalar R (Fintype.card I) q * diagonalCoefficient M θ q := by
  classical
  let D := Fin 2 × Fin q
  let θ' : I → ColumnCoeffs I D R := fun i => C (C (θ i))
  have weights (t : D) (i : I) : C (C (colorWeight θ q t i)) = colorWeight θ' q t i := by
    by_cases h : t.1=0 <;> simp [colorWeight,h,θ']
  rw [← row_product_permanent,split_coefficients,physical_rows]
  simp_rw [weights]
  rw [colored_product]
  let c : R := (-2)^Fintype.card I * (q.factorial:R)^2
  have sI : (-2 : ColumnCoeffs I D R)^Fintype.card I * (q.factorial : ColumnCoeffs I D R)^2 =
      C (C c) := by simp only [c,map_mul,map_pow,map_neg,map_ofNat,map_natCast]
  rw [sI,coeff_C_mul,main_columns]
  have dc := diagonalCoefficient_map (C : R →+* MvPolynomial D R) M θ q
  change C (diagonalCoefficient M θ q) = diagonalCoefficient (M.map C) (fun i => C (θ i)) q at dc
  rw [← dc]
  rw [show C c * (dummySum D R ^ (2*q)*C (diagonalCoefficient M θ q)) =
      C (c*diagonalCoefficient M θ q) * dummySum D R ^ (2*q) by simp only [map_mul]; ring,
      coeff_C_mul,dummy_sum_coefficient]
  dsimp [c,projectionScalar]
  ring

end CompactSelector

namespace CompactSelector
open MvPolynomial Finset
open Geometry Geometry.Selector
variable {σ V : Type} [Fintype σ] [Fintype V] [DecidableEq V]

theorem padded_projection (m : ℕ) (hm : Fintype.card V ≤ m)
    (P : Matrix V V (MvPolynomial σ ℂ)) (hP : ∀ i j, (P i j).totalDegree ≤ 1) :
    ∃ g : Fin m × Fin m → MvPolynomial σ ℂ,
      (∀ i, (g i).totalDegree ≤ 1) ∧ bind₁ g (PEqualNP.Gct.permPoly ℂ m) = P.permanent := by
  classical
  let U := Fin (m-Fintype.card V)
  let e : Fin m ≃ V ⊕ U := Fintype.equivOfCardEq (by simp [U]; omega)
  let B : Matrix (V ⊕ U) (V ⊕ U) (MvPolynomial σ ℂ) := Matrix.fromBlocks P 0 0 1
  let g (ij : Fin m × Fin m) := B (e ij.1) (e ij.2)
  refine ⟨g,?_,?_⟩
  · have hB (i j : V ⊕ U) : (B i j).totalDegree ≤ 1 := by
      rcases i with i|i <;> rcases j with j|j
      · exact hP _ _
      · simp [B,Matrix.fromBlocks]
      · simp [B,Matrix.fromBlocks]
      · by_cases h : i=j <;> simp [B,Matrix.fromBlocks,Matrix.one_apply,h]
    intro ij
    exact hB _ _
  · have sub : bind₁ g (PEqualNP.Gct.permPoly ℂ m) = (B.submatrix e e).permanent := by
      simp [PEqualNP.Gct.permPoly,Matrix.permanent,Matrix.mvPolynomialX,g]
    rw [sub,permanent_reindex_equiv,show B = Matrix.fromBlocks P 0 0 1 from rfl,
      permanent_block_diagonal,Matrix.permanent_one,mul_one]

theorem compact_affine {I D : Type} [DecidableEq I] (M : Matrix I I (MvPolynomial σ ℂ))
    (a : D → I → ℂ) (hm : ∀ i j, (M i j).totalDegree ≤ 1) :
    ∀ i j, (compactMatrix M (fun t j => C (a t j)) i j).totalDegree ≤ 1 := by
  intro i j
  rcases i with ⟨i,r⟩|i|t <;> rcases j with ⟨j,c⟩|j|v <;>
    simp only [compactMatrix,H] <;> (try split_ifs) <;>
    first | exact hm _ _ | simp [show (-2 : MvPolynomial σ ℂ) = C (-2 : ℂ) from by simp only [map_neg,map_ofNat]]

end CompactSelector

open MvPolynomial Geometry
namespace CompactSelector

theorem smooth_witness {k : ℕ} (hk : 128 ≤ k) :
    let n := 2*k
    let q := Parameters.selectorIndex n
    let d := EffectiveParameters.sectionSize n
    ∃ (θ : Fin n → ℂ) (H : Variables n × Fin d → ℂ),
      let G := SliceParameters.linearSection H (coefficientPolynomial n q θ)
      G.IsHomogeneous (n-2*q) ∧
      ∀ x : Fin d → ℂ, (∀ j, eval x (pderiv j G) = 0) → x = 0 := by
  classical
  dsimp only
  let n := 2*k
  let q := Parameters.selectorIndex n
  let d := EffectiveParameters.sectionSize n
  let K := AlgebraicClosure (ZMod 2)
  have hn : 128 ≤ n := by dsimp [n]; omega
  obtain ⟨θ,hθ⟩ := exists_effective_critical_bound (K := K) hn
  have hs := EffectiveParameters.sectionSize_bounds hn
  have hd : 2 ≤ d := hs.1
  have hu : d ≤ n^2 := hs.2
  have hr : 2 ≤ n-2*q := by dsimp [q,Parameters.selectorIndex]; omega
  have hn2 : 0 < n^2 := pow_pos (by omega) _
  have hc : Fintype.card (Variables n) = n^2 := by simp [Variables,pow_two]
  have hv : Fintype.card (Variables n) = (n^2-1)+1 := by omega
  let F := Selector.integralCoefficientFamily n q
  have hdim : ringKrullDim (MvPolynomial (Variables n) K ⧸ Ideal.span (Set.range (fun i =>
      pderiv i (map (eval₂Hom (Int.castRingHom K) θ) F)))) ≤ (n^2-d : ℕ) := by
    dsimp [F]
    rw [Selector.integralCoefficientFamily_specialize]
    exact hθ
  have hne := SliceParameters.nonzero_of_gradientDimension
    (map (eval₂Hom (Int.castRingHom K) θ) F) (n^2-d) hdim
    (by omega : n^2-d < Fintype.card (Variables n))
  have ex := SliceParameters.exists_complex_smooth_section_finite hv F
    (Selector.integralCoefficientFamily_homogeneous n q) θ hne hdim
    (by omega : n^2-d+(d-1) < (n^2-1)+1)
  have hd1 : d-1+1=d := by omega
  rw [hd1] at ex
  obtain ⟨t,H,h⟩ := ex
  have hF : map (eval₂Hom (Int.castRingHom ℂ) t) F = coefficientPolynomial n q t :=
    Selector.integralCoefficientFamily_complex n q t
  dsimp only at h
  rw [hF] at h
  refine ⟨t,H,h.2.1,fun x hx => h.2.2 x ?_ hx⟩
  have hzero (i : Fin d) : eval x (pderiv i (SliceParameters.linearSection H (coefficientPolynomial n q t))) = 0 := hx i
  have hEuler := congrArg (eval x) h.2.1.sum_X_mul_pderiv
  simp only [map_sum,map_mul,hzero,mul_zero,Finset.sum_const_zero,map_nsmul] at hEuler
  have hr0 : ((n-2*q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n-2*q ≠ 0)
  rw [nsmul_eq_mul] at hEuler
  exact (mul_eq_zero.mp hEuler.symm).resolve_left hr0

end CompactSelector

namespace CompactSelector
open Geometry Geometry.Selector MvPolynomial
theorem section_projection {n d m q : ℕ} (θ : Fin n → ℂ) (H : Variables n × Fin d → ℂ)
    (hb : 4*n+2*q ≤ m)
    (hG : (SliceParameters.linearSection H (coefficientPolynomial n q θ)).IsHomogeneous (n-2*q))
    (hg : ∀ x : Fin d → ℂ, (∀ i, eval x (pderiv i
      (SliceParameters.linearSection H (coefficientPolynomial n q θ))) = 0) → x = 0) :
    ∃ (G : MvPolynomial (Fin d) ℂ) (g : Fin m × Fin m → MvPolynomial (Fin d) ℂ),
      G.IsHomogeneous (n-2*q) ∧ (∀ x : Fin d → ℂ, (∀ i, eval x (pderiv i G) = 0) → x = 0) ∧
      (∀ i, (g i).totalDegree ≤ 1) ∧ bind₁ g (PEqualNP.Gct.permPoly ℂ m) = G := by
  classical
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) ℂ) :=
    fun i j => SliceParameters.sectionForm H (i,j)
  let V := Vertex (Fin n) (Fin 2 × Fin q)
  let P : Matrix V V (MvPolynomial (Fin d) ℂ) := compactMatrix M (colorWeight (fun i => C (θ i)) q)
  have hcard : Fintype.card V ≤ m := by
    simp only [V,Vertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  have hw (t : Fin 2 × Fin q) (i : Fin n) : colorWeight (fun i => (C (θ i) : MvPolynomial (Fin d) ℂ)) q t i =
      C (colorWeight θ q t i) := by by_cases h : t.1=0 <;> simp [colorWeight,h]
  have ha : ∀ i j, (P i j).totalDegree ≤ 1 := by
    dsimp only [P]
    rw [show colorWeight (fun i => (C (θ i) : MvPolynomial (Fin d) ℂ)) q =
        (fun t i => C (colorWeight θ q t i)) from funext (fun t => funext (hw t))]
    apply compact_affine
    intro i j
    by_cases hz : M i j=0
    · simp [hz]
    · exact ((SliceParameters.sectionForm_homogeneous H (i,j)).totalDegree hz).le
  obtain ⟨g,hgdeg,hgperm⟩ := padded_projection m hcard P ha
  let G := SliceParameters.linearSection H (coefficientPolynomial n q θ)
  let c := projectionScalar ℂ n q
  have hc : c ≠ 0 := by
    dsimp [c,projectionScalar]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have section_eq : G = diagonalCoefficient M (fun i => C (θ i)) q := by
    have h := diagonalCoefficient_map (SliceParameters.linearSection H).toRingHom
      (Matrix.of fun i j : Fin n => (X (i,j) : MvPolynomial (Variables n) ℂ))
      (fun i => C (θ i)) q
    simpa [G,coefficientPolynomial,SliceParameters.linearSection,M] using h
  have hperm : P.permanent = C c * G := by
    rw [section_eq]
    dsimp only [P]
    rw [compact_projection,Fintype.card_fin]
    congr 1
    simp only [c,projectionScalar,map_mul,map_pow,map_neg,map_ofNat,map_natCast]
  refine ⟨C c*G,g,?_,?_,hgdeg,hgperm.trans hperm⟩
  · simpa using (isHomogeneous_C (σ:=Fin d) c).mul hG
  · intro x hx
    apply hg x
    intro i
    have h := hx i
    simpa [pderiv_mul,hc] using h

end CompactSelector

end PEqualNP.Outside.L_gct_025_aux
open PEqualNP.Outside.L_gct_025_aux

open Geometry CompactSelector
theorem PEqualNP.Outside.L_gct_025 : (∀ k : ℕ, 128 ≤ k → ∃ (r d : ℕ) (G : MvPolynomial (Fin d) ℂ) (g : Fin (11 * k) × Fin (11 * k) → MvPolynomial (Fin d) ℂ), k ≤ 3 * r ∧ k ^ 2 ≤ 100 * d + 100 ∧ G.IsHomogeneous r ∧ (∀ x : Fin d → ℂ, (∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i G) = 0) → x = 0) ∧ (∀ i, (g i).totalDegree ≤ 1) ∧ MvPolynomial.bind₁ g (PEqualNP.Gct.permPoly ℂ (11 * k)) = G) := by
  intro k hk
  let n := 2*k
  let q := Parameters.selectorIndex n
  let d := EffectiveParameters.sectionSize n
  obtain ⟨θ,H,hom,smooth⟩ := smooth_witness hk
  obtain ⟨hr,hd,hsize⟩ := doubled_budget hk
  obtain ⟨G,g,hG,hgrad,hg,hperm⟩ := section_projection θ H hsize hom smooth
  exact ⟨n-2*q,d,G,g,hr,hd,hG,hgrad,hg,hperm⟩
