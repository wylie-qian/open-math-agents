import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.MDO4.ContactContinuation

open MvPolynomial

open Filter Topology

open scoped BigOperators ContDiff IntermediateField NNReal Topology

variable {K : Type*} [Field K] {m n : ℕ}

private noncomputable def specialize (x : Fin n → K) (r : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => if i.val < r then C (x i) else X i

private noncomputable def partialIdeal (x : Fin n → K) (r : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (specialize x r).toRingHom

private instance partialIdeal_prime (x : Fin n → K) (r : ℕ) : (partialIdeal x r).IsPrime :=
  RingHom.ker_isPrime _

private theorem partialIdeal_le (x : Fin n → K) {r s : ℕ} (hrs : r ≤ s) :
    partialIdeal x r ≤ partialIdeal x s := by
  have he : (specialize x s).comp (specialize x r) = specialize x s := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i.val < r
    · simp [specialize, hi, hi.trans_le hrs]
    · simp [specialize, hi]
  intro p hp
  change specialize x r p = 0 at hp
  change specialize x s p = 0
  rw [← he]
  simp [hp]

private theorem partialIdeal_lt (x : Fin n → K) {r s : ℕ} (hrs : r < s) (hs : s ≤ n) :
    partialIdeal x r < partialIdeal x s := by
  refine lt_of_le_not_ge (partialIdeal_le x hrs.le) ?_
  intro h
  let i : Fin n := ⟨r, hrs.trans_le hs⟩
  have hp : X i - C (x i) ∈ partialIdeal x s := by
    change specialize x s (X i - C (x i)) = 0
    simp [specialize, i, hrs]
  have hz : specialize x r (X i - C (x i)) = 0 := h hp
  have he := congrArg (MvPolynomial.eval fun _ => x i + 1) hz
  simp [specialize, i] at he

private theorem partialIdeal_last (x : Fin n → K) :
    partialIdeal x n = vanishingIdeal K {x} := by
  let f : MvPolynomial (Fin n) K →ₐ[K] K := aeval x
  have h : specialize x n = (Algebra.ofId K _).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [specialize, f, Algebra.ofId_apply]
  ext p
  rw [mem_vanishingIdeal_singleton_iff]
  change specialize x n p = 0 ↔ f p = 0
  rw [h]
  change C (f p) = 0 ↔ f p = 0
  simp

theorem point_height_ge (x : Fin n → K) : (n : ℕ∞) ≤ (vanishingIdeal K {x}).height := by
  have h (r : ℕ) (hr : r ≤ n) : (r : ℕ∞) ≤ (partialIdeal x r).height := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ]
      calc
        (r : ℕ∞) + 1 ≤ (partialIdeal x r).height + 1 := by gcongr; exact ih (by omega)
        _ ≤ (partialIdeal x (r + 1)).height :=
          Ideal.height_add_one_le_of_lt_of_isPrime (partialIdeal_lt x (Nat.lt_succ_self r) hr)
  rw [← partialIdeal_last x]
  exact h n le_rfl

noncomputable def fiberIdeal (f : Fin m → MvPolynomial (Fin n) K) (x : Fin n → K) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range fun i => f i - C (aeval x (f i)))

theorem mem_zeroLocus_fiberIdeal (f : Fin m → MvPolynomial (Fin n) K) (x y : Fin n → K) :
    y ∈ zeroLocus K (fiberIdeal f x) ↔ ∀ i, aeval y (f i) = aeval x (f i) := by
  rw [fiberIdeal, zeroLocus_span]
  simp [sub_eq_zero]

theorem exists_minimal_prime_lt_point (f : Fin m → MvPolynomial (Fin n) K)
    (x : Fin n → K) (hm : m < n) :
    ∃ P ∈ (fiberIdeal f x).minimalPrimes, P < vanishingIdeal K {x} := by
  classical
  let g (i : Fin m) := f i - C (aeval x (f i))
  let s := Finset.univ.image g
  have hs : (s : Set (MvPolynomial (Fin n) K)) = Set.range g := by simp [s]
  have hle : fiberIdeal f x ≤ vanishingIdeal K {x} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  have hP' : P ∈ (Ideal.span (s : Set (MvPolynomial (Fin n) K))).minimalPrimes := by
    rw [hs]
    exact hP
  have hcard : s.card ≤ m := by simpa [s] using Finset.card_image_le (s := Finset.univ) (f := g)
  have hPm : P.height ≤ (m : ℕ∞) := (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP').trans
    (by exact_mod_cast hcard)
  refine ⟨P, hP, lt_of_le_of_ne hPx (fun he => ?_)⟩
  rw [he] at hPm
  exact (not_le_of_gt (by exact_mod_cast hm : (m : ℕ∞) < n)) ((point_height_ge x).trans hPm)

theorem exists_curve_prime_lt_point [IsAlgClosed K] (P : Ideal (MvPolynomial (Fin n) K))
    [P.IsPrime] (x : Fin n → K) (hP : P < vanishingIdeal K {x}) :
    ∃ Q : Ideal (MvPolynomial (Fin n) K), Q.IsPrime ∧ P ≤ Q ∧ Q < vanishingIdeal K {x} ∧
      ringKrullDim (MvPolynomial (Fin n) K ⧸ Q) = 1 ∧
      ∃ g : Polynomial K →ₐ[K] (MvPolynomial (Fin n) K ⧸ Q), Function.Injective g ∧ g.Finite := by
  let M := vanishingIdeal K {x}
  obtain ⟨⟨Q, hQ⟩, hPQ, hcov⟩ := @exists_le_covBy_of_lt {I : Ideal (MvPolynomial (Fin n) K) // I.IsPrime}
    ⟨P, inferInstance⟩ ⟨M, inferInstance⟩ _ _ hP
  have hQM : Q < M := hcov.lt
  let S := MvPolynomial (Fin n) K ⧸ Q
  let f : MvPolynomial (Fin n) K →+* S := Ideal.Quotient.mk Q
  let N : Ideal S := M.map f
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = Q := Ideal.mk_ker
  have hMker : RingHom.ker f ≤ M := by rw [hker]; exact hQM.le
  have hN : N.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hf hMker
  have hNM : N.comap f = M := by
    change (M.map f).comap f = M
    rw [Ideal.comap_map_of_surjective _ hf, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr hQM.le]
  have hN0 : N ≠ ⊥ := by
    intro hz
    apply hQM.ne
    rw [← hker, RingHom.ker_eq_comap_bot, ← hz, hNM]
  have hNhi : N.height ≤ 1 := by
    apply Ideal.height_le_iff.mpr
    intro I hI hIN
    let J := I.comap f
    have hJQ : Q ≤ J := by rw [← hker]; exact Ideal.ker_le_comap f
    have hmono : StrictMono (Ideal.comap f) :=
      (show Monotone (Ideal.comap f) from fun _ _ h => Ideal.comap_mono h).strictMono_of_injective
        (Ideal.comap_injective_of_surjective f hf)
    have hJM : J < M := hNM ▸ hmono hIN
    have hJ : J = Q := by
      apply le_antisymm _ hJQ
      by_contra h
      exact hcov.2 (show (⟨Q, hQ⟩ : {p : Ideal (MvPolynomial (Fin n) K) // p.IsPrime}) <
        ⟨J, inferInstance⟩ from lt_of_le_not_ge hJQ h) hJM
    have hI₀ : I = ⊥ := Ideal.comap_injective_of_surjective f hf
      (hJ.trans (hker.symm.trans (RingHom.ker_eq_comap_bot f)))
    rw [hI₀, Ideal.height_bot]
    exact zero_lt_one
  obtain ⟨d, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg K S
  let R := MvPolynomial (Fin d) K
  letI aRS : Algebra R S := g.toRingHom.toAlgebra
  letI : Module R S := @Algebra.toModule R S _ _ aRS
  letI : Module.Finite R S := RingHom.finite_algebraMap.mpr hgfin
  letI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hginj
  let J := N.comap (algebraMap R S)
  have hJmax : J.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal N
  have : N.LiesOver J := ⟨rfl⟩
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJmax
  have hdy : (d : ℕ∞) ≤ J.height := hy ▸ point_height_ge y
  have hJle : J.height ≤ N.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown J N]
    exact le_self_add
  have hdle : d ≤ 1 := by exact_mod_cast (hdy.trans (hJle.trans hNhi))
  have hlow : (1 : WithBot ℕ∞) ≤ ringKrullDim S := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hN0)
    rw [Ideal.height_bot, zero_add] at h
    exact (WithBot.coe_le_coe.mpr h).trans (Ideal.height_le_ringKrullDim_of_isPrime (I := N))
  have hupper : ringKrullDim S ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro I J h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (show I.asIdeal < J.asIdeal from h)
  have hdimR : ringKrullDim R = d := by simp [R]
  have hd0 : d ≠ 0 := by
    intro h
    have hdim := hlow.trans hupper
    rw [hdimR, h, Nat.cast_zero] at hdim
    exact (not_le_of_gt zero_lt_one) hdim
  have hdone : d = 1 := by omega
  have hdimS : ringKrullDim S = 1 := le_antisymm (hupper.trans_eq (by simp [hdimR, hdone])) hlow
  subst d
  let e := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm
  exact ⟨Q, hQ, hPQ, hQM, hdimS, g.comp e.toAlgHom, hginj.comp e.injective,
    hgfin.comp (RingHom.Finite.of_surjective e.toRingHom e.surjective)⟩

private theorem isMaximal_of_prime_ne_bot_of_dim_le_one {A : Type*} [CommRing A] [IsDomain A]
    (hA : ringKrullDim A ≤ 1) (I : Ideal A) [I.IsPrime] (hI : I ≠ ⊥) : I.IsMaximal := by
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I Ideal.IsPrime.ne_top'
  suffices h : I = J by exact h ▸ hJ
  by_contra h
  have hlo : (1 : ℕ∞) ≤ I.height := by
    simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hI)
  have hhi : (2 : ℕ∞) ≤ J.height := by
    calc
      2 = 1 + 1 := by norm_num
      _ ≤ I.height + 1 := by gcongr
      _ ≤ J.height := Ideal.height_add_one_le_of_lt_of_isPrime (hIJ.lt_of_ne h)
  have h₂ : ((2 : ℕ∞) : WithBot ℕ∞) ≤ 1 :=
    (WithBot.coe_le_coe.mpr hhi).trans ((Ideal.height_le_ringKrullDim_of_isPrime (I := J)).trans hA)
  exact (by norm_num : ¬ ((2 : ℕ∞) : WithBot ℕ∞) ≤ 1) h₂

theorem exists_parameter_multiple_of_ne_zero [IsAlgClosed K] (Q : Ideal (MvPolynomial (Fin n) K))
    [Q.IsPrime] (hQ : ringKrullDim (MvPolynomial (Fin n) K ⧸ Q) ≤ 1)
    (g : Polynomial K →ₐ[K] (MvPolynomial (Fin n) K ⧸ Q))
    (b : MvPolynomial (Fin n) K ⧸ Q) (hb : b ≠ 0) :
    ∃ a : Polynomial K, a ≠ 0 ∧ b ∣ g a := by
  let A := MvPolynomial (Fin n) K ⧸ Q
  let M : Submonoid A := (nonZeroDivisors (Polynomial K)).map g.toRingHom
  by_contra! h
  have hdisj : Disjoint (Ideal.span ({b} : Set A) : Set A) M := by
    apply Set.disjoint_left.mpr
    rintro _ hz ⟨r, hr, rfl⟩
    exact h r (nonZeroDivisors.ne_zero hr) (Ideal.mem_span_singleton.mp hz)
  obtain ⟨I, hI, hbe, hIs⟩ := Ideal.exists_le_prime_disjoint (Ideal.span {b}) M hdisj
  have hIb : b ∈ I := hbe (Ideal.subset_span (Set.mem_singleton b))
  have hI₀ : I ≠ ⊥ := fun hIeq => hb (Ideal.mem_bot.mp (hIeq ▸ hIb))
  have hIm : I.IsMaximal := isMaximal_of_prime_ne_bot_of_dim_le_one hQ I hI₀
  let e : MvPolynomial (Fin n) K →+* A := Ideal.Quotient.mk Q
  have hes : Function.Surjective e := Ideal.Quotient.mk_surjective
  have hIcomap : (I.comap e).IsMaximal := Ideal.comap_isMaximal_of_surjective e hes
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hIcomap
  obtain ⟨p, hp⟩ := hes (g Polynomial.X)
  let c := aeval x p
  have hpc : p - C c ∈ I.comap e := by
    rw [hx, mem_vanishingIdeal_singleton_iff]
    simp [c]
  have heq : e (p - C c) = g (Polynomial.X - Polynomial.C c) := by
    rw [map_sub, map_sub, hp]
    congr 1
    exact (g.commutes c).symm
  have hzI : g (Polynomial.X - Polynomial.C c) ∈ I := heq ▸ hpc
  have hzM : g (Polynomial.X - Polynomial.C c) ∈ M :=
    ⟨_, mem_nonZeroDivisors_of_ne_zero (Polynomial.X_sub_C_ne_zero _), rfl⟩
  exact (Set.disjoint_left.mp hIs) hzI hzM

theorem exists_finite_fraction_map_of_curve [IsAlgClosed K] (Q : Ideal (MvPolynomial (Fin n) K))
    [Q.IsPrime] (hQ : ringKrullDim (MvPolynomial (Fin n) K ⧸ Q) ≤ 1)
    (g : Polynomial K →ₐ[K] (MvPolynomial (Fin n) K ⧸ Q)) (hg : Function.Injective g) :
    ∃ φ : FractionRing (Polynomial K) →+* FractionRing (MvPolynomial (Fin n) K ⧸ Q),
      φ.Finite ∧ ∀ p : Polynomial K, φ (algebraMap (Polynomial K) _ p) = algebraMap _ _ (g p) := by
  let R := Polynomial K
  let A := MvPolynomial (Fin n) K ⧸ Q
  let F := FractionRing R
  let E := FractionRing A
  let M : Submonoid A := (nonZeroDivisors R).map g.toRingHom
  have hMle : M ≤ nonZeroDivisors A := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun hz => nonZeroDivisors.ne_zero hp (hg (hz.trans (map_zero _).symm)))
  have hM : ∀ b ∈ nonZeroDivisors A, ∃ a ∈ M, b ∣ a := by
    intro b hb
    obtain ⟨a, ha, ha'⟩ := exists_parameter_multiple_of_ne_zero Q hQ g b (nonZeroDivisors.ne_zero hb)
    exact ⟨g a, ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩, ha'⟩
  have : IsLocalization M E := (IsLocalization.iff_of_le_of_exists_dvd M _ hMle hM).mpr inferInstance
  let φ : F →+* E := IsLocalization.map E g.toRingHom (Submonoid.le_comap_map (nonZeroDivisors R))
  have hgt : g.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K R)
    have he : g.toRingHom.comp (algebraMap K R) = algebraMap K A :=
      RingHom.ext fun k => g.commutes k
    exact he.symm ▸ (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType K A))
  have hφ : φ.FiniteType := RingHom.finiteType_localizationPreserves g.toRingHom
    (nonZeroDivisors R) F E hgt
  let _ : Algebra F E := φ.toAlgebra
  have : Algebra.FiniteType F E := hφ
  have hf : Module.Finite F E := finite_of_finite_type_of_isJacobsonRing F E
  refine ⟨φ, hf, fun p => ?_⟩
  exact IsLocalization.map_eq _ _

theorem exists_distinct_point_of_prime_lt [IsAlgClosed K] (P : Ideal (MvPolynomial (Fin n) K))
    [P.IsPrime] (x : Fin n → K) (hPx : P < vanishingIdeal K {x}) :
    ∃ y ∈ zeroLocus K P, y ≠ x := by
  obtain ⟨p, hpx, hpP⟩ := SetLike.exists_of_lt hPx
  have hp : p ∉ vanishingIdeal K (zeroLocus K P) := by simpa using hpP
  rw [mem_vanishingIdeal_iff] at hp
  push Not at hp
  obtain ⟨y, hy, hpy⟩ := hp
  refine ⟨y, hy, fun he => ?_⟩
  subst y
  exact hpy ((mem_vanishingIdeal_singleton_iff x p).mp hpx)

private theorem contraction_eq_bot [IsAlgClosed K] (P : Ideal (MvPolynomial (Fin n) K))
    [P.IsPrime] (f : MvPolynomial (Fin n) K) (hf : ∀ t : K, f - C t ∉ P) :
    P.comap (Polynomial.aeval f : Polynomial K →ₐ[K] MvPolynomial (Fin n) K).toRingHom = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro q hq
  rw [Ideal.mem_bot]
  by_contra hn
  let a := Ideal.Quotient.mk P f
  have he : Polynomial.aeval a = (Ideal.Quotient.mkₐ K P).comp (Polynomial.aeval f) := by
    apply Polynomial.algHom_ext
    simp [a]
  have ha : IsIntegral K a := IsAlgebraic.isIntegral ⟨q, hn, by
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq⟩
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible ha)
  have hmon := (minpoly.monic ha).leadingCoeff
  have h := minpoly.aeval K a
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg, hmon, Polynomial.C_1, one_mul,
    map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h
  apply hf (-(minpoly K a).coeff 0)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  change a - algebraMap K (MvPolynomial (Fin n) K ⧸ P) (-(minpoly K a).coeff 0) = 0
  simpa [map_neg, sub_neg_eq_add] using h

theorem injective_parameter_of_nonconstant [IsAlgClosed K] (Q : Ideal (MvPolynomial (Fin n) K))
    [Q.IsPrime] (f : MvPolynomial (Fin n) K) (hf : ∀ t : K, f - C t ∉ Q) :
    Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk Q f)) := by
  apply (injective_iff_map_eq_zero (Polynomial.aeval (R := K) (Ideal.Quotient.mk Q f)).toRingHom).mpr
  intro p hp
  have hcomp : Polynomial.aeval (R := K) (Ideal.Quotient.mk Q f) =
      (Ideal.Quotient.mkₐ K Q).comp (Polynomial.aeval f) := by
    apply Polynomial.algHom_ext
    simp
  change (Polynomial.aeval (R := K) (Ideal.Quotient.mk Q f)) p = 0 at hp
  rw [hcomp] at hp
  have hp' : Ideal.Quotient.mk Q (Polynomial.aeval f p) = 0 := hp
  have hmem : p ∈ Q.comap (Polynomial.aeval f : Polynomial K →ₐ[K] _).toRingHom := by
    change Polynomial.aeval f p ∈ Q
    exact Ideal.Quotient.eq_zero_iff_mem.mp hp'
  rwa [contraction_eq_bot Q f hf, Ideal.mem_bot] at hmem

noncomputable def specializePolynomial (P : Polynomial (Polynomial ℂ)) (t : ℂ) : Polynomial ℂ :=
  P.map (Polynomial.evalRingHom t)

noncomputable def rootLocus (P : Polynomial (Polynomial ℂ)) : Set (ℂ × ℂ) :=
  {p | (specializePolynomial P p.1).eval p.2 = 0}

theorem contDiff_eval_pair (P : Polynomial (Polynomial ℂ)) :
    ContDiff ℂ ⊤ (fun p : ℂ × ℂ => (specializePolynomial P p.1).eval p.2) := by
  simp_rw [specializePolynomial, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Polynomial.coe_evalRingHom]
  have hcoeff (i : ℕ) : ContDiff ℂ ⊤ (fun p : ℂ × ℂ => (P.coeff i).eval p.1) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  fun_prop (disch := exact hcoeff _)

theorem exists_local_root_graph (P : Polynomial (Polynomial ℂ)) (p : ℂ × ℂ)
    (hp : p ∈ rootLocus P) (hsimple : (specializePolynomial P p.1).derivative.eval p.2 ≠ 0) :
    ∃ ψ : ℂ → ℂ, ContDiffAt ℂ ⊤ ψ p.1 ∧ ψ p.1 = p.2 ∧
      (∀ᶠ t in 𝓝 p.1, (t, ψ t) ∈ rootLocus P) ∧
      (∀ᶠ q in 𝓝 p, q ∈ rootLocus P ↔ ψ q.1 = q.2) := by
  let F (q : ℂ × ℂ) := (specializePolynomial P q.1).eval q.2
  have hF : ContDiffAt ℂ ⊤ F p := (contDiff_eval_pair P).contDiffAt
  let d := (specializePolynomial P p.1).derivative.eval p.2
  have hline : HasFDerivAt (fun z : ℂ => (p.1, z)) (ContinuousLinearMap.inr ℂ ℂ ℂ) p.2 := by
    simpa using ((ContinuousLinearMap.inr ℂ ℂ ℂ).hasFDerivAt (x := p.2)).const_add (p.1, 0)
  have hpartial : HasFDerivAt (fun z : ℂ => (specializePolynomial P p.1).eval z)
      ((1 : ℂ →L[ℂ] ℂ).smulRight d) p.2 := ((specializePolynomial P p.1).hasDerivAt p.2).hasFDerivAt
  have hD : fderiv ℂ F p ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      (1 : ℂ →L[ℂ] ℂ).smulRight d := by
    have he := ((hF.differentiableAt (by simp)).hasFDerivAt).comp p.2 hline
    exact he.unique hpartial
  have hinv : (fderiv ℂ F p ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hD]
    have hd : d ≠ 0 := hsimple
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := d⁻¹ • (1 : ℂ →L[ℂ] ℂ)) ?_ ?_
    · ext
      simp [smul_eq_mul, hd]
    · ext
      simp [smul_eq_mul, hd]
  have hn : (⊤ : ℕ∞ω) ≠ 0 := by simp
  let ψ := hF.implicitFunction hn hinv
  have h0 : F p = 0 := hp
  refine ⟨ψ, hF.contDiffAt_implicitFunction hn hinv, hF.implicitFunction_apply_self hn hinv, ?_, ?_⟩
  · simpa [rootLocus, ψ, F, h0] using hF.eventually_apply_implicitFunction hn hinv
  · simpa [rootLocus, ψ, F, h0] using hF.eventually_apply_eq_iff_implicitFunction hn hinv

def rootProjection (P : Polynomial (Polynomial ℂ)) : rootLocus P → ℂ :=
  fun p => p.val.1

private theorem continuous_rootProjection (P : Polynomial (Polynomial ℂ)) :
    Continuous (rootProjection P) := continuous_fst.comp continuous_subtype_val

private theorem isClosed_rootLocus (P : Polynomial (Polynomial ℂ)) : IsClosed (rootLocus P) :=
  isClosed_eq (contDiff_eval_pair P).continuous continuous_const

private theorem specialize_monic (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) (a : ℂ) :
    (specializePolynomial P a).Monic := hP.map _

theorem isProperMap_rootProjection (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) :
    IsProperMap (rootProjection P) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_rootProjection P, fun {T} hT => ?_⟩
  let g (a : ℂ) : ℝ≥0 := (∑ j ∈ Finset.range P.natDegree, ‖(P.coeff j).eval a‖₊) + 1
  have hcoeff (j : ℕ) : Continuous (fun a : ℂ => (P.coeff j).eval a) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have hg : Continuous g := continuous_finsetSum _ (fun j _ => (hcoeff j).nnnorm) |>.add continuous_const
  obtain ⟨R, hR⟩ := (hT.image hg).bddAbove
  have himage : Subtype.val '' ((rootProjection P) ⁻¹' T) = rootLocus P ∩ Prod.fst ⁻¹' T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
    · rintro ⟨hp, hpt⟩
      exact ⟨⟨p, hp⟩, hpt, rfl⟩
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [himage]
  refine (hT.prod (isCompact_closedBall (0 : ℂ) (R : ℝ))).of_isClosed_subset
    ((isClosed_rootLocus P).inter (hT.isClosed.preimage continuous_fst)) ?_
  rintro ⟨a, b⟩ ⟨hb, ha⟩
  refine ⟨ha, ?_⟩
  let p := specializePolynomial P a
  have hm : p.Monic := specialize_monic P hP a
  have hd : p.natDegree = P.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom a) (by simp [hP])
  have hB : p.cauchyBound ≤ g a := by
    rw [Polynomial.cauchyBound, hm.leadingCoeff, nnnorm_one, div_one]
    change (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) + 1 ≤
      (∑ j ∈ Finset.range P.natDegree, ‖(P.coeff j).eval a‖₊) + 1
    apply add_le_add_left
    rw [hd]
    apply Finset.sup_le
    intro j hj
    have he : p.coeff j = (P.coeff j).eval a := by
      simp [p, specializePolynomial, Polynomial.coe_evalRingHom]
    rw [he]
    exact Finset.single_le_sum (f := fun i => ‖(P.coeff i).eval a‖₊) (fun _ _ => zero_le) hj
  have hn : ‖b‖₊ ≤ R := ((Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero hb).le.trans hB).trans
    (hR (Set.mem_image_of_mem g ha))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact_mod_cast hn

private theorem finite_rootProjection_fiber (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) (a : ℂ) :
    ((rootProjection P) ⁻¹' {a}).Finite := by
  let g (p : rootLocus P) := p.val.2
  have hs : g '' ((rootProjection P) ⁻¹' {a}) ⊆ {b | (specializePolynomial P a).IsRoot b} := by
    rintro _ ⟨p, hp, rfl⟩
    have h : p.val.1 = a := hp
    have he : (specializePolynomial P p.val.1).IsRoot (g p) := p.property
    change (specializePolynomial P a).IsRoot (g p)
    simpa only [h] using he
  apply ((Polynomial.finite_setOfPred_isRoot (specialize_monic P hP a).ne_zero).subset hs).of_finite_image
  intro u hu v hv h
  apply Subtype.ext
  exact Prod.ext ((show u.val.1 = a from hu).trans (show v.val.1 = a from hv).symm) h

private theorem isLocalHomeomorphOn_rootProjection (P : Polynomial (Polynomial ℂ))
    (V : Set ℂ) (hV : ∀ a ∈ V, ∀ b : ℂ, (specializePolynomial P a).eval b = 0 →
      (specializePolynomial P a).derivative.eval b ≠ 0) :
    IsLocalHomeomorphOn (rootProjection P) ((rootProjection P) ⁻¹' V) := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro p hp
  obtain ⟨ψ, hψ, hψp, _, hgraph⟩ := exists_local_root_graph P p.val p.property
    (hV p.val.1 hp p.val.2 p.property)
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.mp hψ.analyticAt.eventually_analyticAt
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.mp hgraph
  let G (a : ℂ) := (a, ψ a)
  have hG : ContinuousOn G O := continuousOn_id.prodMk
    (fun a ha => (hO a ha).continuousAt.continuousWithinAt)
  let B := O ∩ G ⁻¹' W
  have hBo : IsOpen B := hG.isOpen_inter_preimage hOo hWo
  have hpB : p.val.1 ∈ B := ⟨hpO, by simpa [G, hψp] using hpW⟩
  let S := (Subtype.val : rootLocus P → ℂ × ℂ) ⁻¹' W ∩ rootProjection P ⁻¹' B
  have hSo : IsOpen S := (hWo.preimage continuous_subtype_val).inter
    (hBo.preimage (continuous_rootProjection P))
  let forward (q : S) : B := ⟨q.val.val.1, q.property.2⟩
  let inv (a : B) : S :=
    ⟨⟨G a.val, (hW (G a.val) a.property.2).mpr rfl⟩, a.property.2, a.property⟩
  have hGc : Continuous (fun a : B => G a.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hG.mono Set.inter_subset_left)
  let e : S ≃ₜ B :=
    { toFun := forward
      invFun := inv
      left_inv q := by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl ((hW q.val.val q.property.1).mp q.val.property)
      right_inv a := Subtype.ext rfl
      continuous_toFun := ((continuous_rootProjection P).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hGc.subtype_mk _).subtype_mk _ }
  refine ⟨S, hSo.mem_nhds ⟨hpW, hpB⟩, ?_⟩
  exact hBo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

theorem isCoveringMapOn_rootProjection (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (V : Set ℂ) (hV : ∀ a ∈ V, ∀ b : ℂ, (specializePolynomial P a).eval b = 0 →
      (specializePolynomial P a).derivative.eval b ≠ 0) : IsCoveringMapOn (rootProjection P) V :=
  (isProperMap_rootProjection P hP).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun a _ => finite_rootProjection_fiber P hP a) (isLocalHomeomorphOn_rootProjection P V hV)

private theorem exists_polynomial_multiple_in_base {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (p : Polynomial F) :
    ∃ a : R, a ≠ 0 ∧ ∃ q : Polynomial R,
      q.map (algebraMap R F) = Polynomial.C (algebraMap R F a) * p := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) p.support p.coeff
  have h := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap R F)
      (Polynomial.C (algebraMap R F (s : R)) * p)).mpr (fun i => by
    rw [Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · obtain ⟨r, hr⟩ := hs i hi
      exact ⟨r, by simpa only [Algebra.smul_def] using hr⟩
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      exact ⟨0, map_zero _⟩)
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp h
  exact ⟨s, nonZeroDivisors.coe_ne_zero s, q, hq⟩

private theorem adjoin_scaled_primitive {F E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} {s : F} (hs : s ≠ 0) (hx : F⟮x⟯ = ⊤) :
    F⟮algebraMap F E s * x⟯ = ⊤ := by
  rw [eq_top_iff, ← hx, IntermediateField.adjoin_simple_le_iff]
  let B := F⟮algebraMap F E s * x⟯
  have h := B.mul_mem (B.algebraMap_mem s⁻¹)
    (IntermediateField.mem_adjoin_simple_self F (algebraMap F E s * x))
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul] at h

theorem exists_primitive_presentation_of_curve [IsAlgClosed K] [CharZero K]
    (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]
    (hQ : ringKrullDim (MvPolynomial (Fin n) K ⧸ Q) ≤ 1)
    (g : Polynomial K →ₐ[K] (MvPolynomial (Fin n) K ⧸ Q)) (hg : Function.Injective g) :
    ∃ (a : MvPolynomial (Fin n) K ⧸ Q) (P : Polynomial (Polynomial K)),
      P.Monic ∧ (P.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable ∧
        (∀ p, Polynomial.eval₂ g.toRingHom a p = 0 ↔ P ∣ p) ∧
        ∀ b : MvPolynomial (Fin n) K ⧸ Q, ∃ d : Polynomial K, d ≠ 0 ∧
          ∃ p : Polynomial (Polynomial K), Polynomial.eval₂ g.toRingHom a p = g d * b := by
  let R := Polynomial K
  let A := MvPolynomial (Fin n) K ⧸ Q
  let F := FractionRing R
  let E := FractionRing A
  obtain ⟨φ, hφ, hφg⟩ := exists_finite_fraction_map_of_curve Q hQ g hg
  let _ : Algebra R A := g.toRingHom.toAlgebra
  let _ : Algebra F E := φ.toAlgebra
  let _ : Algebra R E := ((algebraMap A E).comp g.toRingHom).toAlgebra
  let _ : SMul A E := (inferInstance : Algebra A E).toSMul
  let _ : SMul R E := (inferInstance : Algebra R E).toSMul
  let _ : SMul F E := (inferInstance : Algebra F E).toSMul
  have : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq fun p => (hφg p).symm
  have : Module.Finite F E := hφ
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F E
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective A θ
  obtain ⟨d, hd, e, hde⟩ := exists_parameter_multiple_of_ne_zero Q hQ g c (nonZeroDivisors.ne_zero hc)
  let a₀ : A := e * b
  have haq : algebraMap A E a₀ = algebraMap F E (algebraMap R F d) * θ := by
    change algebraMap A E (e * b) = φ (algebraMap R F d) * θ
    rw [hφg, hde, ← hbc, map_mul, map_mul]
    have hc' := (IsFractionRing.injective A E).ne (nonZeroDivisors.ne_zero hc)
    rw [map_zero] at hc'
    change algebraMap A E e * algebraMap A E b =
      (algebraMap A E c * algebraMap A E e) * (algebraMap A E b / algebraMap A E c)
    rw [← mul_div_assoc]
    exact (eq_div_iff hc').mpr (by ring)
  have hprim₀ : F⟮algebraMap A E a₀⟯ = ⊤ := by
    rw [haq]
    exact adjoin_scaled_primitive (mt IsFractionRing.to_map_eq_zero_iff.mp hd) hθ
  obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors R) (algebraMap A E a₀) (Algebra.IsSeparable.isIntegral F _)
  let a : A := g (s : R) * a₀
  have hae : algebraMap A E a = algebraMap R E (s : R) * algebraMap A E a₀ := by
    change algebraMap A E (g (s : R) * a₀) = _
    rw [map_mul]
    rfl
  have ha : IsIntegral R a := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom R A E) (IsFractionRing.injective A E)).mp
    change IsIntegral R (algebraMap A E a)
    rw [hae, ← Algebra.smul_def, ← Submonoid.smul_def]
    exact hs
  have hprim : F⟮algebraMap A E a⟯ = ⊤ := by
    rw [hae, IsScalarTower.algebraMap_apply R F E]
    exact adjoin_scaled_primitive (mt IsFractionRing.to_map_eq_zero_iff.mp (nonZeroDivisors.coe_ne_zero s))
      hprim₀
  let P := minpoly R a
  refine ⟨a, P, minpoly.monic ha, ?_, ?_, ?_⟩
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions F E ha]
    exact Algebra.IsSeparable.isSeparable F (algebraMap A E a)
  · intro p
    exact minpoly.isIntegrallyClosed_dvd_iff ha p
  · intro b
    have h := Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsSeparable.isIntegral F
      (algebraMap A E a)).isAlgebraic hprim
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at h
    obtain ⟨p, hp⟩ := h (algebraMap A E b)
    obtain ⟨q, hq, p', hp'⟩ := exists_polynomial_multiple_in_base (R := R) p
    refine ⟨q, hq, p', (IsFractionRing.injective A E) ?_⟩
    change algebraMap A E (Polynomial.aeval a p') = algebraMap A E (algebraMap R A q * b)
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap F, hp',
      map_mul, Polynomial.aeval_C, hp, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]

private noncomputable def planeEval {K : Type*} [Field K] (t z : K) :
    Polynomial (Polynomial K) →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom t) z

theorem exists_plane_model_of_curve (Q : Ideal (MvPolynomial (Fin n) ℂ)) [Q.IsPrime]
    (hQ : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ Q) ≤ 1)
    (f : MvPolynomial (Fin n) ℂ) (hf : ∀ t : ℂ, f - C t ∉ Q) :
    ∃ (a : MvPolynomial (Fin n) ℂ) (P : Polynomial (Polynomial ℂ)) (d : Polynomial ℂ)
      (N : Fin n → Polynomial (Polynomial ℂ)),
      P.Monic ∧ (P.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))).Separable ∧
      d ≠ 0 ∧
      (∀ x ∈ zeroLocus ℂ Q, (specializePolynomial P (aeval x f)).eval (aeval x a) = 0 ∧
        ∀ i, (specializePolynomial (N i) (aeval x f)).eval (aeval x a) = d.eval (aeval x f) * x i) ∧
      ∀ t z, (specializePolynomial P t).eval z = 0 → d.eval t ≠ 0 →
        let x : Fin n → ℂ := fun i => (specializePolynomial (N i) t).eval z / d.eval t
        x ∈ zeroLocus ℂ Q ∧ aeval x f = t ∧ aeval x a = z := by
  classical
  let R := Polynomial ℂ
  let A := MvPolynomial (Fin n) ℂ ⧸ Q
  let π : MvPolynomial (Fin n) ℂ →+* A := Ideal.Quotient.mk Q
  let g : R →ₐ[ℂ] A := Polynomial.aeval (π f)
  have hg_C (k : ℂ) : g (Polynomial.C k) = π (C k) := by
    change Polynomial.aeval (π f) (Polynomial.C k) = _
    rw [Polynomial.aeval_C]
    rfl
  obtain ⟨a₀, P, hP, hsep, hker, hgen⟩ := exists_primitive_presentation_of_curve Q hQ g
    (injective_parameter_of_nonconstant Q f hf)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Q) a₀
  have ha' : π a = a₀ := ha
  let B := AdjoinRoot P
  let F : B →+* A := AdjoinRoot.lift g.toRingHom a₀ ((hker P).mpr dvd_rfl)
  have hF_C (r : R) : F (AdjoinRoot.of P r) = g r := AdjoinRoot.lift_of _
  have hF_N (p : Polynomial R) : F (AdjoinRoot.mk P p) = p.eval₂ g.toRingHom a₀ :=
    AdjoinRoot.lift_mk _ _
  have hF_inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro y hy
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.mk_eq_zero]
    exact (hker p).mp ((hF_N p).symm.trans hy)
  choose dᵢ hdᵢ Nᵢ hNᵢ using fun i : Fin n => hgen (π (X i))
  let d : R := ∏ i, dᵢ i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hdᵢ i)
  let c (i : Fin n) : R := ∏ j ∈ Finset.univ.erase i, dᵢ j
  have hc (i : Fin n) : c i * dᵢ i = d := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  let N (i : Fin n) : Polynomial R := Polynomial.C (c i) * Nᵢ i
  have hN (i : Fin n) : (N i).eval₂ g.toRingHom a₀ = g d * π (X i) := by
    dsimp only [N]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hNᵢ]
    change g (c i) * (g (dᵢ i) * π (X i)) = _
    rw [← mul_assoc, ← map_mul, hc]
  let b := AdjoinRoot.of P d
  let S := Localization.Away b
  let T := Localization.Away (F b)
  let θ : S →+* T := IsLocalization.Away.map S T F b
  have hθ (y : B) : θ (algebraMap B S y) = algebraMap A T (F y) :=
    IsLocalization.map_eq _ _
  have hθinj : Function.Injective θ := (IsLocalization.Away.map_injective_iff T F b).mpr
    (fun y hy => ⟨0, by rw [hF_inj (hy.trans F.map_zero.symm), mul_zero]⟩)
  have hθsurj : Function.Surjective θ := by
    apply (IsLocalization.Away.map_surjective_iff S T F b).mpr
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := Q) y
    change ∃ u : B, ∃ r : ℕ, F u = F b ^ r * π p
    induction p using MvPolynomial.induction_on with
    | C k =>
      refine ⟨AdjoinRoot.of P (Polynomial.C k), 0, ?_⟩
      simp [hF_C, hg_C]
    | add p q hp hq =>
      obtain ⟨u, r, hu⟩ := hp
      obtain ⟨v, s, hv⟩ := hq
      refine ⟨b ^ s * u + b ^ r * v, r + s, ?_⟩
      simp only [map_add, map_mul, map_pow, hu, hv, pow_add]
      ring
    | mul_X p i hp =>
      obtain ⟨u, r, hu⟩ := hp
      refine ⟨u * AdjoinRoot.mk P (N i), r + 1, ?_⟩
      simp only [map_mul, hF_N, hN, hu, pow_succ, show F b = g d from hF_C d]
      ring
  let e := RingEquiv.ofBijective θ ⟨hθinj, hθsurj⟩
  have hF_root : F (AdjoinRoot.root P) = a₀ := AdjoinRoot.lift_root _
  have parametrizes (μ : A →+* ℂ) (t z : ℂ)
      (hμ : ∀ r, μ (g r) = (Polynomial.evalRingHom t) r) (hz : μ a₀ = z)
      (p : Polynomial R) : μ (p.eval₂ g.toRingHom a₀) = planeEval t z p := by
    rw [Polynomial.hom_eval₂, hz]
    change p.eval₂ (μ.comp g.toRingHom) z = p.eval₂ (Polynomial.evalRingHom t) z
    have he : μ.comp g.toRingHom = Polynomial.evalRingHom t := RingHom.ext hμ
    rw [he]
  refine ⟨a, P, d, N, hP, hsep, hd, ?_, ?_⟩
  · intro x hx
    let μ : A →+* ℂ := Ideal.Quotient.lift Q (aeval x).toRingHom
      (fun p hp => (mem_zeroLocus_iff.mp hx) p hp)
    have hμp (p : MvPolynomial (Fin n) ℂ) : μ (π p) = aeval x p :=
      Ideal.Quotient.lift_mk _ _ _
    let t : ℂ := aeval x f
    let z : ℂ := aeval x a
    have hμ (r : R) : μ (g r) = (Polynomial.evalRingHom t) r := by
      have he : μ.comp g.toRingHom = Polynomial.evalRingHom t := by
        apply Polynomial.ringHom_ext
        · intro k
          change μ (g (Polynomial.C k)) = _
          simp [hg_C, hμp]
        · change μ (Polynomial.aeval (R := ℂ) (π f) Polynomial.X) = _
          rw [Polynomial.aeval_X, hμp]
          simp [t]
      exact DFunLike.congr_fun he r
    have hz : μ a₀ = z := ha' ▸ hμp a
    have hP₀ := parametrizes μ t z hμ hz P
    rw [(hker P).mpr dvd_rfl, map_zero] at hP₀
    refine ⟨?_, fun i => ?_⟩
    · simpa [specializePolynomial, Polynomial.eval_map, planeEval, t, z] using hP₀.symm
    · have hi := parametrizes μ t z hμ hz (N i)
      rw [hN, map_mul, hμ, hμp, MvPolynomial.aeval_X] at hi
      simpa [specializePolynomial, Polynomial.eval_map, planeEval, t, z] using hi.symm
  · intro t z htz hdv
    have htz' : P.eval₂ (Polynomial.evalRingHom t) z = 0 := by
      simpa [specializePolynomial, Polynomial.eval_map] using htz
    let point : B →+* ℂ := AdjoinRoot.lift (Polynomial.evalRingHom t) z htz'
    have hunit : IsUnit (point b) := isUnit_iff_ne_zero.mpr (by
      change AdjoinRoot.lift (Polynomial.evalRingHom t) z htz' (AdjoinRoot.of P d) ≠ 0
      rwa [AdjoinRoot.lift_of])
    let ρ : S →+* ℂ := IsLocalization.Away.lift b hunit
    let μ : A →+* ℂ := ρ.comp (e.symm.toRingHom.comp (algebraMap A T))
    have hμ (y : B) : μ (F y) = point y := by
      change ρ (e.symm (algebraMap A T (F y))) = point y
      rw [← hθ y]
      change ρ (e.symm (e (algebraMap B S y))) = point y
      rw [e.symm_apply_apply]
      exact IsLocalization.Away.lift_eq _ _ _
    have hμ_g (r : R) : μ (g r) = Polynomial.evalRingHom t r := by
      rw [← hF_C, hμ]
      exact AdjoinRoot.lift_of _
    have hμ_a : μ a₀ = z := by rw [← hF_root, hμ]; exact AdjoinRoot.lift_root _
    let x : Fin n → ℂ := fun i => μ (π (X i))
    have hμx : μ.comp π = (aeval x).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro k
        change μ (π (C k)) = aeval x (C k)
        rw [← hg_C, hμ_g]
        simp
      · intro i
        simp [x]
    have hxeq (i : Fin n) : x i = (specializePolynomial (N i) t).eval z / d.eval t := by
      apply (eq_div_iff hdv).mpr
      have hi := parametrizes μ t z hμ_g hμ_a (N i)
      rw [hN, map_mul, hμ_g] at hi
      simpa [specializePolynomial, Polynomial.eval_map, planeEval, x, mul_comm] using hi
    change (fun i => (specializePolynomial (N i) t).eval z / d.eval t) ∈ zeroLocus ℂ Q ∧
      _ ∧ _
    rw [← funext hxeq]
    refine ⟨mem_zeroLocus_iff.mpr (fun p hp => ?_), ?_, ?_⟩
    · have he := DFunLike.congr_fun hμx p
      change μ (π p) = aeval x p at he
      rw [show π p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero] at he
      exact he.symm
    · have he := DFunLike.congr_fun hμx f
      change μ (π f) = aeval x f at he
      have ht := hμ_g Polynomial.X
      rw [show g Polynomial.X = π f from Polynomial.aeval_X _, he] at ht
      simpa using ht
    · have he := DFunLike.congr_fun hμx a
      change μ (π a) = aeval x a at he
      rw [← he, ha', hμ_a]

private theorem exists_bezout_multiple_of_separable {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (P : Polynomial R)
    (hsep : (P.map (algebraMap R F)).Separable) :
    ∃ A B : Polynomial R, ∃ g : R, g ≠ 0 ∧ A * P + B * P.derivative = Polynomial.C g := by
  obtain ⟨A, B, h⟩ := (Polynomial.separable_def' _).mp hsep
  obtain ⟨a, ha, A', hA⟩ := exists_polynomial_multiple_in_base (R := R) A
  obtain ⟨b, hb, B', hB⟩ := exists_polynomial_multiple_in_base (R := R) B
  refine ⟨Polynomial.C b * A', Polynomial.C a * B', a * b, mul_ne_zero ha hb, ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective R F)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB,
    ← Polynomial.derivative_map, map_mul]
  linear_combination (Polynomial.C (algebraMap R F a) * Polynomial.C (algebraMap R F b)) * h

theorem exists_simple_parameters_of_separable (P : Polynomial (Polynomial ℂ))
    (hsep : (P.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))).Separable) :
    ∃ g : Polynomial ℂ, g ≠ 0 ∧
      ∀ a, g.eval a ≠ 0 → ∀ b, (specializePolynomial P a).eval b = 0 →
        (specializePolynomial P a).derivative.eval b ≠ 0 := by
  obtain ⟨A, B, g, hg, h⟩ := exists_bezout_multiple_of_separable P hsep
  refine ⟨g, hg, ?_⟩
  intro a ha b h0 h1
  have he := congrArg (fun Q : Polynomial (Polynomial ℂ) => (specializePolynomial Q a).eval b) h
  simp only [specializePolynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map,
    Polynomial.coe_evalRingHom] at he
  change (specializePolynomial A a).eval b * (specializePolynomial P a).eval b +
    (specializePolynomial B a).eval b * (specializePolynomial P a).derivative.eval b = g.eval a at he
  rw [h0, h1, mul_zero, mul_zero, add_zero] at he
  exact ha he.symm

private noncomputable def rightHalfPlaneHomeomorph : ℂ ≃ₜ {z : ℂ // 0 < z.re} where
  toFun z := ⟨⟨Real.exp z.re, z.im⟩, Real.exp_pos _⟩
  invFun z := ⟨Real.log z.val.re, z.val.im⟩
  left_inv z := Complex.ext (Real.log_exp z.re) rfl
  right_inv z := Subtype.ext (Complex.ext (Real.exp_log z.property) rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Real.continuous_exp.comp Complex.continuous_re).prodMk Complex.continuous_im)
  continuous_invFun := by
    have hlog : Continuous (fun z : {z : ℂ // 0 < z.re} => Real.log z.val.re) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have hz : ContinuousAt (fun z : {z : ℂ // 0 < z.re} => z.val.re) z :=
        (Complex.continuous_re.comp continuous_subtype_val).continuousAt
      exact ContinuousAt.comp (f := fun z : {z : ℂ // 0 < z.re} => z.val.re) (x := z)
        (Real.continuousAt_log z.property.ne') hz
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (hlog.prodMk (Complex.continuous_im.comp continuous_subtype_val))

theorem isPathConnected_rightHalfPlane_sdiff {s : Set ℂ} (hs : s.Finite) :
    IsPathConnected ({z : ℂ | 0 < z.re} \ s) := by
  let H := rightHalfPlaneHomeomorph
  let f : ℂ → ℂ := fun z => (H z).val
  have hf : Function.Injective f := Subtype.val_injective.comp H.injective
  have hs' : (f ⁻¹' s).Finite := hs.preimage hf.injOn
  have hrank : 1 < Module.rank ℝ ℂ := by simp
  have hpath := Set.Countable.isPathConnected_compl_of_one_lt_rank hrank hs'.countable
  have he : f '' (f ⁻¹' s)ᶜ = {z : ℂ | 0 < z.re} \ s := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(H a).property, ha⟩
    · intro hz
      obtain ⟨a, ha⟩ := H.surjective ⟨z, hz.1⟩
      have heq : f a = z := congrArg Subtype.val ha
      refine ⟨a, fun hx => hz.2 ?_, heq⟩
      change f a ∈ s at hx
      exact heq ▸ hx
  rw [← he]
  exact hpath.image (continuous_subtype_val.comp H.continuous)

theorem exists_joined_of_isPathConnected {E : Type*} [TopologicalSpace E]
    (p : E → ℂ) {V : Set ℂ} (hV : IsPathConnected V)
    (hcover : IsCoveringMapOn p V) {x : E} {a : ℂ} (hx : p x ∈ V) (ha : a ∈ V) :
    ∃ y, p y = a ∧ JoinedIn (p ⁻¹' V) x y := by
  have := isPathConnected_iff_pathConnectedSpace.mp hV
  let x' : p ⁻¹' V := ⟨x, hx⟩
  let a' : V := ⟨a, ha⟩
  let γ := PathConnectedSpace.somePath (V.restrictPreimage p x') a'
  obtain ⟨Γ, hΓ, hΓ0⟩ := hcover.isCoveringMap_restrictPreimage.exists_path_lifts γ.toContinuousMap x' γ.source
  refine ⟨(Γ 1).val, ?_, ?_⟩
  · have he := congrArg Subtype.val (congrFun hΓ 1)
    change p (Γ 1).val = (γ 1).val at he
    exact he.trans (congrArg Subtype.val γ.target)
  · refine ⟨⟨⟨fun t => (Γ t).val, continuous_subtype_val.comp Γ.continuous⟩,
      congrArg Subtype.val hΓ0, rfl⟩, fun t => (Γ t).property⟩

theorem exists_analytic_branch_of_convex (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (V : Set ℂ) (hVo : IsOpen V) (hVc : Convex ℝ V)
    (hV : ∀ a ∈ V, ∀ b : ℂ, (specializePolynomial P a).eval b = 0 →
      (specializePolynomial P a).derivative.eval b ≠ 0)
    (p : ℂ × ℂ) (hp : p ∈ rootLocus P) (hpV : p.1 ∈ V) :
    ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ V ∧ ψ p.1 = p.2 ∧ ∀ t ∈ V, (t, ψ t) ∈ rootLocus P := by
  classical
  have := hVc.contractibleSpace ⟨p.1, hpV⟩
  have : SimplyConnectedSpace V := SimplyConnectedSpace.ofContractible V
  have := hVo.locallyPathConnectedSpace
  let a₀ : V := ⟨p.1, hpV⟩
  let e₀ : rootLocus P := ⟨p, hp⟩
  let f : C(V, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨G, hG, _⟩ := (isCoveringMapOn_rootProjection P hP V hV).existsUnique_continuousMap_lifts
    f (a₀ := a₀) (e₀ := e₀) rfl (fun a => a.property)
  let ψ (t : ℂ) := if ht : t ∈ V then (G ⟨t, ht⟩).val.2 else 0
  have hroot (t : ℂ) (ht : t ∈ V) : (t, ψ t) ∈ rootLocus P := by
    have he : (G ⟨t, ht⟩).val.1 = t := congrFun hG.2 ⟨t, ht⟩
    have hf : (t, ψ t) = (G ⟨t, ht⟩).val := Prod.ext he.symm (by simp [ψ, ht])
    exact hf ▸ (G ⟨t, ht⟩).property
  have hψ : ContinuousOn ψ V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : V.domRestrict ψ = fun a : V => (G a).val.2 := by
      funext a
      simp [Set.domRestrict, ψ, a.property]
    rw [he]
    exact (continuous_snd.comp continuous_subtype_val).comp G.continuous
  refine ⟨ψ, ?_, ?_, hroot⟩
  · intro t ht
    obtain ⟨χ, hχ, _, _, hgraph⟩ := exists_local_root_graph P (t, ψ t) (hroot t ht)
      (hV t ht (ψ t) (hroot t ht))
    apply hχ.analyticAt.congr
    have hc : ContinuousAt (fun u : ℂ => (u, ψ u)) t := continuousAt_id.prodMk
      ((hψ t ht).continuousAt (hVo.mem_nhds ht))
    filter_upwards [hc.tendsto.eventually hgraph, hVo.mem_nhds ht] with u hg hu
    exact hg.mp (hroot u hu)
  · simpa only [ψ, dif_pos hpV] using congrArg (fun e : rootLocus P => e.val.2) hG.1

end OMA.MDO4.ContactContinuation

namespace OMA.MDO4.RootDensity

open scoped Topology

open Set Filter Metric ContactContinuation

private theorem distance_product (roots : Multiset ℂ) (z : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ r ∈ roots, ε ≤ ‖z-r‖) :
    ε^roots.card ≤ ‖(roots.map (z-·)).prod‖ := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons r roots ih =>
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,norm_mul,pow_succ']
    exact mul_le_mul (h _ (by simp)) (ih (fun s hs => h s (Multiset.mem_cons_of_mem hs)))
      (pow_nonneg hε _) (norm_nonneg _)

theorem eventually_nearby_root (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    {t₀ z₀ : ℂ} (hroot : (t₀,z₀) ∈ rootLocus P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∃ z, (t,z) ∈ rootLocus P ∧ dist z₀ z < ε := by
  have hc : Continuous (fun t => (specializePolynomial P t).eval z₀) := by
    simp_rw [specializePolynomial,Polynomial.eval_map,Polynomial.eval₂_eq_sum_range,
      Polynomial.coe_evalRingHom]
    have hcoeff (i : ℕ) : Continuous (fun t => (P.coeff i).eval t) := (P.coeff i).continuous
    fun_prop (disch := exact hcoeff _)
  have h0 : (specializePolynomial P t₀).eval z₀ = 0 := hroot
  have small := (hc.norm.tendsto t₀).eventually_lt_const
    (show ‖(specializePolynomial P t₀).eval z₀‖ < ε^P.natDegree by rw [h0,norm_zero]; positivity)
  filter_upwards [small] with t ht
  let f := specializePolynomial P t
  have hm : f.Monic := hP.map _
  have hd : f.natDegree = P.natDegree := hP.natDegree_map _
  have hc' : f.roots.card = P.natDegree :=
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits f)).trans hd
  by_contra! hn
  have hall (r : ℂ) (hr : r ∈ f.roots) : ε ≤ ‖z₀-r‖ :=
    by simpa only [dist_eq_norm_sub] using hn r ((Polynomial.mem_roots hm.ne_zero).mp hr)
  have h := distance_product _ _ _ hε.le hall
  rw [hc',← (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm] at h
  exact (not_lt_of_ge h) ht

theorem mem_closure_good_roots (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (G : Set ℂ) (hG : Dense G) (q : ℂ × ℂ) (hq : q ∈ rootLocus P) :
    q ∈ closure {w ∈ rootLocus P | w.1 ∈ G} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht : ∀ᶠ t in 𝓝 q.1, dist q.1 t < ε := by
    filter_upwards [Metric.ball_mem_nhds q.1 hε] with t ht
    exact (dist_comm _ _).trans_lt (Metric.mem_ball.mp ht)
  have freq := mem_closure_iff_frequently.mp (hG q.1)
  have meet := freq.and_eventually (ht.and (eventually_nearby_root P hP (q.eta ▸ hq) hε))
  obtain ⟨t,hgood,ht,⟨z,hz,he⟩⟩ := meet.exists
  exact ⟨(t,z),⟨hz,hgood⟩,by simpa [Prod.dist_eq] using And.intro ht he⟩

theorem proper_of_monic_coordinates {I : Type*} (V : Set (I → ℂ)) (hV : IsClosed V)
    (T : (I → ℂ) → ℂ) (hT : Continuous T) (P : I → Polynomial (Polynomial ℂ))
    (hP : ∀ i, (P i).Monic) (hroot : ∀ x ∈ V, ∀ i, (T x,x i) ∈ rootLocus (P i)) :
    IsProperMap (fun x : V => T x.val) := by
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨hT.comp continuous_subtype_val,fun {B} hB => ?_⟩
  let K i := (fun u : rootLocus (P i) => u.val.2) '' (rootProjection (P i) ⁻¹' B)
  have hk (i) : IsCompact (K i) :=
    ((isProperMap_rootProjection (P i) (hP i)).isCompact_preimage hB).image
      (continuous_snd.comp continuous_subtype_val)
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' ((fun x : V => T x.val) ⁻¹' B) = V ∩ T ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,hy⟩
    · rintro ⟨hx,hb⟩
      exact ⟨⟨x,hx⟩,hb,rfl⟩
  rw [he]
  apply (isCompact_pi_infinite hk).of_isClosed_subset (hV.inter (hB.isClosed.preimage hT))
  intro x hx i
  exact ⟨⟨(T x,x i),hroot x hx.1 i⟩,hx.2,rfl⟩

theorem finite_fiber_of_monic_coordinates {I : Type*} [Finite I] (V : Set (I → ℂ))
    (T : (I → ℂ) → ℂ) (P : I → Polynomial (Polynomial ℂ)) (hP : ∀ i, (P i).Monic)
    (hroot : ∀ x ∈ V, ∀ i, (T x,x i) ∈ rootLocus (P i)) (t : ℂ) :
    {x ∈ V | T x = t}.Finite := by
  let R i := specializePolynomial (P i) t
  have hf (i) : {z : ℂ | (R i).eval z = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot ((hP i).map (Polynomial.evalRingHom t)).ne_zero
  apply (Set.Finite.pi' hf).subset
  intro x hx i
  have hh := hroot x hx.1 i
  change (specializePolynomial (P i) (T x)).eval (x i) = 0 at hh
  change (specializePolynomial (P i) t).eval (x i) = 0
  rwa [hx.2] at hh

theorem exists_separating_coordinate {n : ℕ} (B : Set (Fin n → ℂ)) (hB : B.Finite)
    (p : Fin n → ℂ) :
    ∃ u : MvPolynomial (Fin n) ℂ, ∀ x ∈ B,
      MvPolynomial.aeval x u = MvPolynomial.aeval p u → x = p := by
  classical
  let code (x : Fin n → ℂ) := ∑ i : Fin n, Polynomial.monomial (i : ℕ) (x i)
  have hcoeff (x : Fin n → ℂ) (j : Fin n) : (code x).coeff j = x j := by
    simp [code,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj]
  have hcode : Function.Injective code := fun x y he => funext fun i =>
    (hcoeff x i).symm.trans ((congrArg (fun q : Polynomial ℂ => q.coeff i) he).trans (hcoeff y i))
  let B' := B \ {p}
  have hr (x : Fin n → ℂ) (hx : x ∈ B') :
      {a | (code x-code p).eval a = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr (hcode.ne hx.2))
  obtain ⟨a,ha⟩ := ((hB.sdiff (t := {p})).biUnion hr).exists_notMem
  let u : MvPolynomial (Fin n) ℂ := ∑ i : Fin n, MvPolynomial.C (a^(i : ℕ))*MvPolynomial.X i
  have heval (x : Fin n → ℂ) : MvPolynomial.aeval x u = (code x).eval a := by
    simp [u,code,Polynomial.eval_finsetSum,Polynomial.eval_monomial,mul_comm]
  refine ⟨u,?_⟩
  intro x hx he
  by_contra hn
  apply ha
  exact mem_iUnion₂.mpr ⟨x,⟨hx,hn⟩,by simpa [Polynomial.eval_sub,← heval] using sub_eq_zero.mpr he⟩

theorem affine_mem_closure_good {X : Type*} [TopologicalSpace X]
    (t u : X → ℂ) (ht : IsProperMap t) (hu : Continuous u) (x₀ : X)
    (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) (hroot : (t x₀,u x₀) ∈ rootLocus P)
    (G : Set ℂ) (hG : Dense G)
    (hsurj : ∀ q ∈ rootLocus P, q.1 ∈ G → ∃ x, t x = q.1 ∧ u x = q.2)
    (hsep : ∀ x, t x = t x₀ → u x = u x₀ → x = x₀) :
    x₀ ∈ closure (t ⁻¹' G) := by
  let F (x : X) := (t x,u x)
  have hF : IsProperMap F := isProperMap_of_comp_of_t2 (ht.continuous.prodMk hu) continuous_fst ht
  have himage : {q ∈ rootLocus P | q.1 ∈ G} ⊆ F '' closure (t ⁻¹' G) := by
    intro q hq
    obtain ⟨x,he,he'⟩ := hsurj q hq.1 hq.2
    exact ⟨x,subset_closure (show t x ∈ G from he ▸ hq.2),Prod.ext he he'⟩
  have hmem := closure_minimal himage (hF.isClosedMap _ isClosed_closure)
    (mem_closure_good_roots P hP G hG _ hroot)
  obtain ⟨x,hx,he⟩ := hmem
  exact hsep x (congrArg Prod.fst he) (congrArg Prod.snd he) ▸ hx

end OMA.MDO4.RootDensity

namespace OMA.MDO4.AffinePlaneImage

open MvPolynomial

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

private theorem affine_point_of_maximal (Q : Ideal (MvPolynomial σ K))
    (N : Ideal (MvPolynomial σ K ⧸ Q)) (hN : N.IsMaximal) :
    ∃ x ∈ zeroLocus K Q, ∀ p : MvPolynomial σ K,
      Ideal.Quotient.mk Q p ∈ N ↔ aeval x p = 0 := by
  let J := N.comap (Ideal.Quotient.mk Q)
  have : N.IsMaximal := hN
  have hJ : J.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  have hmem (p : MvPolynomial σ K) : Ideal.Quotient.mk Q p ∈ N ↔ aeval x p = 0 := by
    change p ∈ J ↔ _
    rw [hx, mem_vanishingIdeal_singleton_iff]
  refine ⟨x, ?_, hmem⟩
  intro p hp
  apply (hmem p).mp
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  exact N.zero_mem

theorem exists_monic_plane_image (Q : Ideal (MvPolynomial σ K)) [Q.IsPrime]
    (g : Polynomial K →ₐ[K] (MvPolynomial σ K ⧸ Q)) (hg : Function.Injective g) (hfin : g.Finite)
    (T u : MvPolynomial σ K) (hT : g Polynomial.X = Ideal.Quotient.mk Q T) :
    ∃ P : Polynomial (Polynomial K), P.Monic ∧
      (∀ p, Polynomial.eval₂ g.toRingHom (Ideal.Quotient.mk Q u) p = 0 ↔ P ∣ p) ∧
      ∀ t z : K, (P.map (Polynomial.evalRingHom t)).eval z = 0 ↔
        ∃ x ∈ zeroLocus K Q, aeval x T = t ∧ aeval x u = z := by
  let R := Polynomial K
  let A := MvPolynomial σ K ⧸ Q
  let π : MvPolynomial σ K →+* A := Ideal.Quotient.mk Q
  let _ : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  have hgi : g.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral hfin
  have hcoeff (c : K) : g (Polynomial.C c) = π (C c) := g.commutes c
  let a := π u
  let P := minpoly R a
  let e := Polynomial.eval₂RingHom g.toRingHom a
  have ha : IsIntegral R a := hgi a
  have hmin (p : Polynomial R) : e p = 0 ↔ P ∣ p := minpoly.isIntegrallyClosed_dvd_iff ha p
  have heC : e.comp Polynomial.C = g.toRingHom := by
    exact RingHom.ext fun c => by simp [e]
  have hei : e.IsIntegral := RingHom.IsIntegral.tower_top Polynomial.C e (heC.symm ▸ hgi)
  refine ⟨P, minpoly.monic ha, hmin, fun t z => ?_⟩
  let ρ := Polynomial.eval₂RingHom (Polynomial.evalRingHom t) z
  rw [Polynomial.eval_map]
  change ρ P = 0 ↔ _
  constructor
  · intro hroot
    have hsurj : Function.Surjective ρ := by
      intro c
      exact ⟨Polynomial.C (Polynomial.C c), by simp [ρ]⟩
    let M := RingHom.ker ρ
    have : M.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ hsurj
    have hker : RingHom.ker e ≤ M := by
      intro p hp
      obtain ⟨q, rfl⟩ := (hmin p).mp (RingHom.mem_ker.mp hp)
      change ρ (P*q) = 0
      rw [map_mul, hroot, zero_mul]
    let _ : Algebra (Polynomial R) A := e.toAlgebra
    have : Algebra.IsIntegral (Polynomial R) A := ⟨hei⟩
    obtain ⟨N, hN, hNM⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) M hker
    change N.comap e = M at hNM
    obtain ⟨x, hx, hmem⟩ := affine_point_of_maximal Q N hN
    have htM : Polynomial.C (Polynomial.X - Polynomial.C t : R) ∈ M := by
      change ρ _ = 0
      simp [ρ]
    have hzM : (Polynomial.X - Polynomial.C (Polynomial.C z) : Polynomial R) ∈ M := by
      change ρ _ = 0
      simp [ρ]
    have htN : π (T - C t) ∈ N := by
      have ht : Polynomial.C (Polynomial.X - Polynomial.C t : R) ∈ N.comap e := hNM.symm ▸ htM
      change e _ ∈ N at ht
      simpa [e, hT, hcoeff, map_sub] using ht
    have hzN : π (u - C z) ∈ N := by
      have hz : (Polynomial.X - Polynomial.C (Polynomial.C z) : Polynomial R) ∈ N.comap e :=
        hNM.symm ▸ hzM
      change e _ ∈ N at hz
      simpa [e, a, hcoeff, map_sub] using hz
    exact ⟨x, hx, sub_eq_zero.mp (by simpa using (hmem _).mp htN),
      sub_eq_zero.mp (by simpa using (hmem _).mp hzN)⟩
  · rintro ⟨x, hx, ht, hz⟩
    let φ : A →+* K := Ideal.Quotient.lift Q (aeval x).toRingHom (mem_zeroLocus_iff.mp hx)
    have hφ (p : MvPolynomial σ K) : φ (π p) = aeval x p := Ideal.Quotient.lift_mk _ _ _
    have hφg : φ.comp g.toRingHom = Polynomial.evalRingHom t := by
      apply Polynomial.ringHom_ext
      · intro c
        change φ (g (Polynomial.C c)) = _
        simp [hcoeff, hφ]
      · change φ (g Polynomial.X) = _
        rw [hT]
        change φ (π T) = _
        simpa [hφ] using ht
    have hφu : φ a = z := (hφ u).trans hz
    have hroot := congrArg φ ((hmin P).mpr dvd_rfl)
    change φ (P.eval₂ g.toRingHom a) = φ 0 at hroot
    rw [map_zero, Polynomial.hom_eval₂, hφg, hφu] at hroot
    exact hroot

end OMA.MDO4.AffinePlaneImage

namespace OMA.MDO4.AffineCurveDensity

open scoped Topology

open Set MvPolynomial RootDensity ContactContinuation

variable {n : ℕ}

private abbrev Poly := MvPolynomial (Fin n) ℂ

private theorem continuous_evaluation (f : Poly (n := n)) :
    Continuous (fun x : Fin n → ℂ => aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp; exact continuous_const
  | add f g hf hg => simpa only [map_add,Pi.add_def] using hf.add hg
  | mul_X f i hf => simpa only [map_mul,aeval_X,Pi.mul_def] using hf.mul (continuous_apply i)

private theorem closed_variety (Q : Ideal (Poly (n := n))) : IsClosed (zeroLocus ℂ Q) := by
  have he : zeroLocus ℂ Q = ⋂ f : Q, {y : Fin n → ℂ | aeval y f.val = 0} := by
    ext y
    simp only [mem_iInter,mem_ofPred_eq,Subtype.forall]
    rfl
  rw [he]
  exact isClosed_iInter fun f => isClosed_eq (continuous_evaluation _) continuous_const

theorem good_points_dense_curve_of_parameter (Q : Ideal (Poly (n := n))) [Q.IsPrime]
    (hQ : ringKrullDim (Poly ⧸ Q) = 1)
    (g : Polynomial ℂ →ₐ[ℂ] (Poly ⧸ Q)) (hginj : Function.Injective g) (hgfin : g.Finite)
    (f : Poly) (hf : f ∉ Q)
    (p : Fin n → ℂ) (hp : p ∈ zeroLocus ℂ Q) :
    p ∈ closure {x ∈ zeroLocus ℂ Q | aeval x f ≠ 0} := by
  classical
  let A := Poly ⧸ Q
  let π := Ideal.Quotient.mk Q
  obtain ⟨T,hT⟩ := (Ideal.Quotient.mk_surjective (I := Q)) (g Polynomial.X)
  let V := zeroLocus ℂ Q
  let t (x : Fin n → ℂ) := aeval x T
  have models (u : Poly) := AffinePlaneImage.exists_monic_plane_image Q g hginj hgfin T u hT.symm
  choose P hP hker hmodel using models
  let polys (i : Fin n) := P (X i)
  have coords (x : Fin n → ℂ) (hx : x ∈ V) (i : Fin n) : (t x,x i) ∈ rootLocus (polys i) :=
    (hmodel (X i) _ _).mpr ⟨x,hx,rfl,aeval_X _ _⟩
  have hproper := proper_of_monic_coordinates V (closed_variety Q) t (continuous_evaluation T)
    polys (fun i => hP (X i)) coords
  have hfinite := finite_fiber_of_monic_coordinates V t polys (fun i => hP (X i)) coords (t p)
  obtain ⟨u,hsep⟩ := exists_separating_coordinate _ hfinite p
  have hf' : π f ≠ 0 := fun hz => hf (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  obtain ⟨b,hb,y,hy⟩ := exists_parameter_multiple_of_ne_zero Q hQ.le g (π f) hf'
  let G := {s : ℂ | b.eval s ≠ 0}
  have hG : Dense G := (Polynomial.finite_setOfPred_isRoot hb).countable.dense_compl ℂ
  let p' : V := ⟨p,hp⟩
  let t' (x : V) := t x.val
  let u' (x : V) := aeval x.val u
  have hnear := affine_mem_closure_good t' u' hproper ((continuous_evaluation u).comp continuous_subtype_val)
    p' (P u) (hP u) ((hmodel u _ _).mpr ⟨p,hp,rfl,rfl⟩) G hG
    (fun q hq _ => by
      obtain ⟨x,hx,ht,hu⟩ := (hmodel u _ _).mp hq
      exact ⟨⟨x,hx⟩,ht,hu⟩)
    (fun x ht hu => Subtype.ext (hsep _ ⟨x.2,ht⟩ hu))
  have hgood : (Subtype.val : V → (Fin n → ℂ)) '' (t' ⁻¹' G) ⊆ {x ∈ V | aeval x f ≠ 0} := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x.2,?_⟩
    intro hv
    let μ : A →+* ℂ := Ideal.Quotient.lift Q (aeval x.val).toRingHom
      (fun z hz => (mem_zeroLocus_iff.mp x.2) z hz)
    have hμ (z : Poly) : μ (π z) = aeval x.val z := Ideal.Quotient.lift_mk _ _ _
    have he : μ.comp g.toRingHom = Polynomial.evalRingHom (t' x) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
        rw [show g (Polynomial.C c) = π (C c) from g.commutes c,hμ]
        simp
      · change μ (g Polynomial.X) = _
        rw [← hT,hμ]
        simp [t',t]
    have hz : μ (g b) = 0 := by rw [hy,map_mul,hμ,hv,zero_mul]
    have he' := DFunLike.congr_fun he b
    exact hx (he'.symm.trans hz)
  exact (closure_mono hgood) (mem_closure_image continuous_subtype_val.continuousAt hnear)

end OMA.MDO4.AffineCurveDensity

namespace OMA.MDO4.ContactFiber

abbrev Indices := Fin 4

noncomputable def value (c : Indices → ℂ) (α β : ℂ) (i j k : Indices) : ℂ :=
  c i * (1 + c j) * (α + β * c k)

theorem swap_last_rows (c : Indices → ℂ) (α β : ℂ) (i j k : Indices) :
    value c α β i j k - value c α β i k j = (α - β) * c i * (c j - c k) := by
  unfold value
  ring

theorem swap_first_last (c : Indices → ℂ) (α β : ℂ) (i j k : Indices) :
    value c α β j i k - value c α β k i j = α * (1 + c i) * (c j - c k) := by
  unfold value
  ring

theorem swap_with_omitted (c : Indices → ℂ) (α β : ℂ) (i j k l : Indices) :
    value c α β i j k - value c α β i j l = β * c i * (1 + c j) * (c k - c l) := by
  unfold value
  ring

private theorem two_outside : ∀ i j : Indices, i ≠ j →
    ∃ k l : Indices, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by decide

private theorem pair_away : ∀ i : Indices, ∃ j k : Indices, j ≠ k ∧ i ≠ j ∧ i ≠ k := by decide

private theorem exists_nonzero_away (a : Indices → ℂ) (ha : Function.Injective a) (i : Indices) :
    ∃ j : Indices, j ≠ i ∧ a j ≠ 0 := by
  obtain ⟨j, k, h, hij, hik⟩ := pair_away i
  by_cases hj : a j = 0
  · exact ⟨k, hik.symm, fun hk => h (ha (hj.trans hk.symm))⟩
  · exact ⟨j, hij.symm, hj⟩

private theorem add_one_injective {c : Indices → ℂ} (hc : Function.Injective c) :
    Function.Injective (fun i => 1 + c i) := by
  intro i j h
  exact hc (add_left_cancel h)

private theorem coefficient_eq (a c : Indices → ℂ) (ha : Function.Injective a)
    (hc : Function.Injective c) (u v : ℂ) (h : ∀ i j k : Indices,
      i ≠ j → i ≠ k → j ≠ k → u * a i * (c j - c k) = v * a i * (c j - c k)) : u = v := by
  obtain ⟨i, _, hai⟩ := exists_nonzero_away a ha 0
  obtain ⟨j, k, hjk, hij, hik⟩ := pair_away i
  exact mul_right_cancel₀ hai (mul_right_cancel₀ (sub_ne_zero.mpr (hc.ne hjk)) (h i j k hij hik hjk))

private theorem recover_vector (a b c d : Indices → ℂ) (ha : Function.Injective a)
    (hc : Function.Injective c) (u v : ℂ) (hu : u ≠ 0) (h : ∀ i j k : Indices,
      i ≠ j → i ≠ k → j ≠ k → u * a i * (c j - c k) = v * b i * (d j - d k)) :
    Function.Injective d ∧ v ≠ 0 ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ i, b i = t * a i := by
  have hnonzero (j k : Indices) (hjk : j ≠ k) : v ≠ 0 ∧ d j - d k ≠ 0 := by
    obtain ⟨i, l, hil, hij, hik, hlj, hlk⟩ := two_outside j k hjk
    have hex : ∃ r : Indices, r ≠ j ∧ r ≠ k ∧ a r ≠ 0 := by
      by_cases hai : a i = 0
      · exact ⟨l, hlj, hlk, fun hl => hil (ha (hai.trans hl.symm))⟩
      · exact ⟨i, hij, hik, hai⟩
    obtain ⟨r, hrj, hrk, har⟩ := hex
    have he := h r j k hrj hrk hjk
    have hp : v * b r * (d j - d k) ≠ 0 := by
      rw [← he]
      exact mul_ne_zero (mul_ne_zero hu har) (sub_ne_zero.mpr (hc.ne hjk))
    exact ⟨fun hv => hp (by simp [hv]), fun hv => hp (by simp [hv])⟩
  have hd : Function.Injective d := by
    intro j k he
    by_contra hjk
    exact (hnonzero j k hjk).2 (sub_eq_zero.mpr he)
  have hv := (hnonzero 0 1 (by decide)).1
  obtain ⟨o, _, hao⟩ := exists_nonzero_away a ha 0
  have hbo : b o ≠ 0 := by
    obtain ⟨j, k, hjk, hoj, hok⟩ := pair_away o
    intro hb
    have he := h o j k hoj hok hjk
    rw [hb, mul_zero, zero_mul] at he
    exact (mul_ne_zero (mul_ne_zero hu hao) (sub_ne_zero.mpr (hc.ne hjk))) he
  refine ⟨hd, hv, b o / a o, div_ne_zero hbo hao, fun i => ?_⟩
  by_cases hio : i = o
  · subst i
    exact (div_mul_cancel₀ _ hao).symm
  obtain ⟨j, k, hjk, hji, hjo, hki, hko⟩ := two_outside i o hio
  have hi := h i j k hji.symm hki.symm hjk
  have ho := h o j k hjo.symm hko.symm hjk
  have hh : v * (d j - d k) * (b i * a o - b o * a i) = 0 := by
    linear_combination a i * ho - a o * hi
  have he := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hv (hnonzero j k hjk).2)
  field_simp [hao]
  exact sub_eq_zero.mp he

theorem differences_determine_spectrum (c d : Indices → ℂ) (hc : Function.Injective c)
    (α β α' β' : ℂ) (hnz : α ≠ 0 ∨ β ≠ 0)
    (h : ∀ i j k i' j' k' : Indices, i ≠ j → i ≠ k → j ≠ k →
      i' ≠ j' → i' ≠ k' → j' ≠ k' →
      value c α β i j k - value c α β i' j' k' =
        value d α' β' i j k - value d α' β' i' j' k') :
    c = d ∧ α = α' ∧ β = β' := by
  have h₁ (i j k : Indices) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (α - β) * c i * (c j - c k) = (α' - β') * d i * (d j - d k) := by
    simpa only [swap_last_rows] using h i j k i k j hij hik hjk hik hij hjk.symm
  have h₂ (i j k : Indices) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      α * (1 + c i) * (c j - c k) = α' * (1 + d i) * (d j - d k) := by
    simpa only [swap_first_last] using h j i k k i j hij.symm hjk hik hik.symm hjk.symm hij
  have h₃ (i j k l : Indices) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hil : i ≠ l) (hjl : j ≠ l) :
      β * c i * (1 + c j) * (c k - c l) = β' * d i * (1 + d j) * (d k - d l) := by
    simpa only [swap_with_omitted] using h i j k i j l hij hik hjk hij hil hjl
  have hc₁ := add_one_injective hc
  have hcd : c = d := by
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := hnz.resolve_left (not_not.mpr hα)
      have hΔ : α - β ≠ 0 := by simpa [hα] using hβ
      obtain ⟨hd, _, t, ht, ht0⟩ := recover_vector c d c d hc hc _ _ hΔ h₁
      have hα' : α' = 0 := by
        apply coefficient_eq (fun i => 1 + d i) d (add_one_injective hd) hd α' 0
        intro i j k hij hik hjk
        simpa [hα] using (h₂ i j k hij hik hjk).symm
      have hcoeff : β = β' * t^2 := by
        apply coefficient_eq c c hc hc β (β' * t^2)
        intro i j k hij hik hjk
        have he := h₁ i j k hij hik hjk
        simp only [hα, hα', zero_sub, ht0] at he
        linear_combination -he
      funext j
      obtain ⟨i, hij, hci⟩ := exists_nonzero_away c hc j
      obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := two_outside i j hij
      have he := h₃ i j k l hij hki.symm hkj.symm hli.symm hlj.symm
      rw [ht0 i, ht0 k, ht0 l] at he
      have hs : (β * c i * (c k - c l)) * (c j - d j) = 0 := by
        linear_combination he - (c i * (1 + d j) * (c k - c l)) * hcoeff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
        (mul_ne_zero (mul_ne_zero hβ hci) (sub_ne_zero.mpr (hc.ne hkl))))
    · by_cases hΔ : α - β = 0
      · have hβ : β = α := (sub_eq_zero.mp hΔ).symm
        obtain ⟨hd, _, t, ht, ht0⟩ := recover_vector (fun i => 1 + c i) (fun i => 1 + d i)
          c d hc₁ hc _ _ hα h₂
        have hΔ' : α' - β' = 0 := by
          apply coefficient_eq d d hd hd (α' - β') 0
          intro i j k hij hik hjk
          simpa [hΔ] using (h₁ i j k hij hik hjk).symm
        have hβ' : β' = α' := (sub_eq_zero.mp hΔ').symm
        have hdiff (j k : Indices) : d j - d k = t * (c j - c k) := by
          linear_combination ht0 j - ht0 k
        have hcoeff : α = α' * t^2 := by
          apply coefficient_eq (fun i => 1 + c i) c hc₁ hc α (α' * t^2)
          intro i j k hij hik hjk
          have he := h₂ i j k hij hik hjk
          rw [ht0 i, hdiff j k] at he
          linear_combination he
        funext i
        obtain ⟨j, hji, hcj⟩ := exists_nonzero_away (fun j => 1 + c j) hc₁ i
        obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := two_outside i j hji.symm
        have he := h₃ i j k l hji.symm hki.symm hkj.symm hli.symm hlj.symm
        rw [hβ, hβ', ht0 j, hdiff k l] at he
        have hs : (α * (1 + c j) * (c k - c l)) * (c i - d i) = 0 := by
          linear_combination he - (d i * (1 + c j) * (c k - c l)) * hcoeff
        exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
          (mul_ne_zero (mul_ne_zero hα hcj) (sub_ne_zero.mpr (hc.ne hkl))))
      · obtain ⟨_, _, t, _, ht⟩ := recover_vector c d c d hc hc _ _ hΔ h₁
        obtain ⟨_, _, u, _, hu⟩ := recover_vector (fun i => 1 + c i) (fun i => 1 + d i)
          c d hc₁ hc _ _ hα h₂
        have heq : (t - u) * (c 0 - c 1) = 0 := by
          linear_combination hu 0 - hu 1 - ht 0 + ht 1
        have htu : t = u := sub_eq_zero.mp
          ((mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr (hc.ne (by decide))))
        have hu1 : u = 1 := by
          have hh := ht 0
          rw [htu] at hh
          linear_combination hh - hu 0
        funext i
        simpa [htu, hu1] using (ht i).symm
  subst d
  have hα' := coefficient_eq (fun i => 1 + c i) c hc₁ hc α α' h₂
  have hΔ' := coefficient_eq c c hc hc (α - β) (α' - β') h₁
  refine ⟨rfl, hα', ?_⟩
  linear_combination hα' - hΔ'

noncomputable def matchingScore (c : Indices → ℂ) (α β : ℂ) (σ : Equiv.Perm Indices) : ℂ :=
  value c α β (σ 0) (σ 1) (σ 2)

set_option maxRecDepth 8192 in
private theorem realize_assignment : ∀ i j k : Indices, i ≠ j → i ≠ k → j ≠ k →
    ∃ σ : Equiv.Perm Indices, σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by decide

theorem matching_differences_determine_spectrum (c d : Indices → ℂ) (hc : Function.Injective c)
    (α β α' β' : ℂ) (hnz : α ≠ 0 ∨ β ≠ 0)
    (h : ∀ σ τ : Equiv.Perm Indices,
      matchingScore c α β σ - matchingScore c α β τ =
        matchingScore d α' β' σ - matchingScore d α' β' τ) :
    c = d ∧ α = α' ∧ β = β' := by
  apply differences_determine_spectrum c d hc α β α' β' hnz
  intro i j k l m n hij hik hjk hlm hln hmn
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := realize_assignment i j k hij hik hjk
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ := realize_assignment l m n hlm hln hmn
  simpa only [matchingScore, hσ0, hσ1, hσ2, hτ0, hτ1, hτ2] using h σ τ

end OMA.MDO4.ContactFiber

namespace OMA.MDO4.SpectralMatching

open scoped BigOperators Matrix

open Matrix

set_option maxRecDepth 8000 in
def basisIndex : Fin 14 → Fin 24 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 16, 18]

set_option maxRecDepth 8000 in
def hessian {K : Type*} [CommRing K] (x : Fin 14 → K) : Matrix (Fin 14) (Fin 14) K :=
  !![-2 * x 6, x 5 + x 6, 2 * x 6, -x 6, -x 6, x 1 + x 6, -2 * x 0 + x 1 - x 10 + x 12 + x 13 + 2 * x 2 - x 3 - x 4 + x 5 - 2 * x 6 - x 7 + x 8, -x 6, -x 13 + x 6, 0, -x 6, 0, x 6, x 6 - x 8;
    x 5 + x 6, -2 * x 5, -x 5 - x 6, x 5, x 5, x 0 - 2 * x 1 + x 10 - x 12 - x 13 - x 2 + x 3 + x 4 - 2 * x 5 + x 6 + x 7 - x 8, x 0 - x 2 + x 5, -x 10 + x 13 + x 5, x 10 - x 5, 0, x 5 - x 7 + x 8, 0, -x 5, -x 5 + x 7;
    2 * x 6, -x 5 - x 6, -2 * x 6, x 6, x 6, -x 1 - x 6, 2 * x 0 - x 1 + x 10 - x 13 - 2 * x 2 + x 3 + x 4 - x 5 + 2 * x 6 + x 7 - x 8, x 6, x 13 - x 6, -x 11, x 6, -x 9, 0, -x 6 + x 8;
    -x 6, x 5, x 6, 0, -x 5, x 1 + x 13 - x 4, -x 0 - x 10 + x 2, -x 13, 0, x 10, -x 6 + x 9, 0, 0, x 5 - x 7;
    -x 6, x 5, x 6, -x 5, 0, x 1 - x 3 + x 8, -x 0 + x 2 - x 7, x 11 - x 6, -x 10 + x 5, 0, -x 8, x 7, 0, 0;
    x 1 + x 6, x 0 - 2 * x 1 + x 10 - x 12 - x 13 - x 2 + x 3 + x 4 - 2 * x 5 + x 6 + x 7 - x 8, -x 1 - x 6, x 1 + x 13 - x 4, x 1 - x 3 + x 8, -2 * x 1, x 0 + x 1 - x 2, x 1, -x 1 + x 4, 0, x 1, 0, -x 1, -x 1 + x 3;
    -2 * x 0 + x 1 - x 10 + x 12 + x 13 + 2 * x 2 - x 3 - x 4 + x 5 - 2 * x 6 - x 7 + x 8, x 0 - x 2 + x 5, 2 * x 0 - x 1 + x 10 - x 13 - 2 * x 2 + x 3 + x 4 - x 5 + 2 * x 6 + x 7 - x 8, -x 0 - x 10 + x 2, -x 0 + x 2 - x 7, x 0 + x 1 - x 2, -2 * x 0 + 2 * x 2, -x 0 + x 2 - x 4, x 0 - x 2, 0, -x 0 + x 2 - x 3, 0, x 0, x 0 - x 2;
    -x 6, -x 10 + x 13 + x 5, x 6, -x 13, x 11 - x 6, x 1, -x 0 + x 2 - x 4, 0, 0, 0, -x 1, x 4, 0, x 1 - x 3;
    -x 13 + x 6, x 10 - x 5, x 13 - x 6, 0, -x 10 + x 5, -x 1 + x 4, x 0 - x 2, 0, 0, 0, x 1 - x 4, 0, 0, -x 0 + x 2;
    0, 0, -x 11, x 10, 0, 0, 0, 0, 0, 0, x 3, -x 2, 0, 0;
    -x 6, x 5 - x 7 + x 8, x 6, -x 6 + x 9, -x 8, x 1, -x 0 + x 2 - x 3, -x 1, x 1 - x 4, x 3, 0, 0, 0, 0;
    0, 0, -x 9, 0, x 7, 0, 0, x 4, 0, -x 2, 0, 0, 0, 0;
    x 6, -x 5, 0, 0, 0, -x 1, x 0, 0, 0, 0, 0, 0, 0, 0;
    x 6 - x 8, -x 5 + x 7, -x 6 + x 8, x 5 - x 7, 0, -x 1 + x 3, x 0 - x 2, x 1 - x 3, -x 0 + x 2, 0, 0, 0, 0, 0]

set_option maxRecDepth 8000 in
theorem sum14 {K : Type*} [AddCommMonoid K] (v : Fin 14 → K) :
    ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 + v 13 := by
  simp [Fin.sum_univ_succ, add_assoc]

end OMA.MDO4.SpectralMatching

namespace MDO4.Certificate

open scoped BigOperators

abbrev Perm := Equiv.Perm (Fin 4)

def code (σ : Perm) : ℕ :=
  1111 + 1000 * (σ 0).val + 100 * (σ 1).val + 10 * (σ 2).val + (σ 3).val

noncomputable section

end

end MDO4.Certificate

namespace OMA.MDO4.RelaxedOrders

abbrev Perm := Equiv.Perm (Fin 4)

def permutation : Fin 24 → Perm := ![
  ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
  ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩,
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
  ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
  ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩,
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
  ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩,
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩,
  ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
  ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩,
  ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
  ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
  ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩,
  ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩,
  ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩,
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
  ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩]

end OMA.MDO4.RelaxedOrders

namespace OMA.MDO4.SpectralCubic

open scoped BigOperators Matrix Topology

open Matrix SpectralMatching

open RelaxedOrders (permutation)

set_option maxRecDepth 8000 in
def products {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  fun p => ∏ i, A i (permutation p i)

set_option maxRecDepth 8000 in
def coordinates {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 14 → K :=
  fun i => products A (basisIndex i)

set_option maxRecDepth 8000 in
private def otherIndices (i : Fin 4) : Fin 3 → Fin 4 :=
  (![![1,2,3], ![0,2,3], ![0,1,3], ![0,1,2]] : Fin 4 → Fin 3 → Fin 4) i

set_option maxRecDepth 8000 in
def minor3 {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) : K :=
  (A.submatrix (otherIndices i) (otherIndices j)).det

set_option maxRecDepth 8000 in
private theorem minor3_expand {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    minor3 A i j =
      let z r s := A (otherIndices i r) (otherIndices j s)
      z 0 0 * z 1 1 * z 2 2 - z 0 0 * z 1 2 * z 2 1
      - z 0 1 * z 1 0 * z 2 2 + z 0 1 * z 1 2 * z 2 0
      + z 0 2 * z 1 0 * z 2 1 - z 0 2 * z 1 1 * z 2 0 :=
  Matrix.det_fin_three (A.submatrix (otherIndices i) (otherIndices j))

set_option maxRecDepth 8000 in
private def minorQuadrics {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) : Fin 14 → K :=
  let m := minor3 A
  ![A 0 1 * A 1 0 * A 2 3 * A 3 2 *
      (-A 0 0 * m 0 0 + A 1 0 * m 1 0 + A 1 2 * m 1 2 + A 3 1 * m 3 1),
    A 0 1 * A 1 0 * A 3 3 *
      (A 0 2 * A 2 1 * m 0 1 - A 0 2 * A 2 2 * m 0 2 - A 2 2 * A 2 3 * m 2 3 -
        A 2 1 * A 3 2 * m 3 1 + A 2 2 * A 3 3 * m 3 3),
    A 0 1 * A 1 0 * A 2 3 * A 3 2 *
      (A 0 0 * m 0 0 - A 0 1 * m 0 1 - A 1 3 * m 1 3 - A 2 1 * m 2 1),
    A 0 1 * A 1 0 * A 2 1 * A 3 2 * A 3 3 * m 3 1,
    A 0 1 * A 1 0 * A 1 2 * A 2 3 * A 3 3 * m 1 3,
    A 0 0 * A 2 3 * A 3 2 *
      (-A 1 1 * A 1 2 * m 1 2 - A 1 1 * A 2 0 * m 2 0 + A 1 2 * A 2 1 * m 2 2 -
        A 1 1 * A 3 2 * m 3 2 + A 1 1 * A 3 3 * m 3 3),
    A 0 0 * A 3 3 *
      (-A 0 2 * A 1 1 * A 2 1 * m 0 1 + A 0 2 * A 1 1 * A 2 2 * m 0 2 +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1) * A 2 3 * m 2 3 + A 1 1 * A 2 1 * A 3 2 * m 3 1 -
        A 1 2 * A 2 1 * A 3 2 * m 3 2 - (A 1 1 * A 2 2 - A 1 2 * A 2 1) * A 3 3 * m 3 3),
    A 0 0 * A 1 0 * A 2 1 * A 2 3 * A 3 2 * m 2 0,
    -(A 0 0 * A 1 0 * A 2 1 * A 3 2 * A 3 3 * m 3 0),
    0,
    A 0 0 * A 0 1 * A 1 2 * A 2 3 * A 3 2 * m 0 2,
    0,
    0,
    -(A 0 0 * A 0 1 * A 1 2 * A 2 3 * A 3 3 * m 0 3)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8500000 in
private theorem hessian_coordinates_formula {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (i : Fin 14) :
    (hessian (coordinates A) *ᵥ coordinates A) i = 2 * minorQuadrics A i := by
  fin_cases i <;>
    simp [hessian, coordinates, products, permutation, basisIndex, Matrix.mulVec, dotProduct,
      sum14, Fin.prod_univ_four, minorQuadrics, minor3_expand, otherIndices] <;> ring

set_option maxRecDepth 8000 in
theorem hessian_coordinates_of_minors {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (hm : ∀ i j, minor3 A i j = 0) :
    hessian (coordinates A) *ᵥ coordinates A = 0 := by
  funext i
  rw [hessian_coordinates_formula]
  fin_cases i <;> simp [minorQuadrics, hm]

set_option maxRecDepth 8000 in
theorem minors_eq_zero_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) : ∀ i j, minor3 A i j = 0 := by
  intro i j
  by_contra h
  have hl := Matrix.rank_of_det_ne_zero h
  have hu := (Matrix.rank_submatrix_le A (otherIndices i) (otherIndices j)).trans hr
  rw [hl] at hu
  norm_num at hu

set_option maxRecDepth 8000 in
theorem hessian_coordinates_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) :
    hessian (coordinates A) *ᵥ coordinates A = 0 :=
  hessian_coordinates_of_minors A (minors_eq_zero_of_rank_le_two A hr)

set_option maxRecDepth 8000 in
def ones {K : Type*} [One K] : Fin 14 → K := fun _ => 1

set_option maxRecDepth 8000 in
def interpolate {K : Type*} [CommRing K] (x : Fin 14 → K) : Fin 24 → K :=
  ![x 0, x 1, x 2, x 3, x 4, x 0 - x 1 - x 2 + x 3 + x 4,
    x 5, x 6, x 7, x 8, x 9, x 5 - x 6 - x 7 + x 8 + x 9,
    x 10, x 11, x 0 - x 2 - x 5 + x 7 + x 10, x 1 - x 3 - x 6 + x 8 + x 11,
    x 12, -x 0 + x 1 + x 2 - x 3 + x 5 - x 6 - x 7 + x 8 + x 12,
    x 13, x 5 - x 6 - x 10 + x 11 + x 13, x 1 - x 4 - x 6 + x 9 + x 13,
    x 1 + x 2 - x 3 - x 4 + x 5 - 2*x 6 - x 7 + x 8 + x 9 - x 10 + x 11 + x 13,
    -x 0 + x 1 + x 2 - x 4 + x 5 - x 6 - x 10 + x 12 + x 13,
    -x 0 + x 1 + 2*x 2 - x 3 - x 4 + x 5 - x 6 - x 7 + x 8 - x 10 + x 12 + x 13]

set_option maxRecDepth 8000 in
private def interpolationMinors {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) : Fin 24 → K :=
  let m i j := A i j * minor3 A i j
  ![0, 0, 0, 0, 0, -m 0 0, 0, 0, 0, 0, 0, -m 0 1, 0, 0, -m 3 3, -m 2 3,
    0, -m 0 2 - m 2 3 + m 3 3, 0, -m 1 0, -m 3 2,
    m 0 3 - m 1 0 - m 1 2 - m 3 2, -m 2 0 - m 3 2 + m 3 3,
    m 0 0 - m 1 0 - m 1 2 - m 3 1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem products_interpolation_formula {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (p : Fin 24) :
    products A p - interpolate (coordinates A) p = interpolationMinors A p := by
  fin_cases p <;>
    simp [interpolate, coordinates, products, permutation, basisIndex, Fin.prod_univ_four,
      interpolationMinors, minor3_expand, otherIndices] <;> ring

set_option maxRecDepth 8000 in
theorem interpolate_coordinates_of_rank_le_two {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hr : A.rank ≤ 2) : interpolate (coordinates A) = products A := by
  have hm := minors_eq_zero_of_rank_le_two A hr
  funext p
  symm
  apply sub_eq_zero.mp
  rw [products_interpolation_formula]
  fin_cases p <;> simp [interpolationMinors, hm]

end OMA.MDO4.SpectralCubic

namespace OMA.MDO4

open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def weight (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℝ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re

end OMA.MDO4

namespace OMA.MDO4.DenseNodes

open scoped BigOperators

noncomputable def liftedVertex {n : Type*} (i j l : n) (c : n → ℂ)
    (σ : Equiv.Perm n) : ℂ × ℂ :=
  let P := c (σ i) * (1 + c (σ j))
  (P, P * c (σ l))

def HasSupport {n : Type*} [Fintype n] [DecidableEq n] (w : Equiv.Perm n → ℝ)
    (i j l : n) (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ s : Equiv.Perm n, (∑ τ, w τ * f (liftedVertex i j l c τ)) ≤ f (liftedVertex i j l c s)

noncomputable def coordinateFunctional (a : Fin 4 → ℝ) : (ℂ × ℂ) →ₗ[ℝ] ℝ :=
  a 0 • (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ)) +
  a 1 • (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℂ)) +
  a 2 • (Complex.reLm.comp (LinearMap.snd ℝ ℂ ℂ)) +
  a 3 • (Complex.imLm.comp (LinearMap.snd ℝ ℂ ℂ))

theorem coordinate_apply (a : Fin 4 → ℝ) (z : ℂ × ℂ) :
    coordinateFunctional a z = a 0 * z.1.re + a 1 * z.1.im + a 2 * z.2.re + a 3 * z.2.im := by
  simp [coordinateFunctional, smul_eq_mul]

theorem coordinate_evals (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (z : ℂ × ℂ) :
    coordinateFunctional ![f (1, 0), f (Complex.I, 0), f (0, 1), f (0, Complex.I)] z = f z := by
  have hz : z = z.1.re • ((1 : ℂ), (0 : ℂ)) + z.1.im • (Complex.I, 0) +
      z.2.re • (0, 1) + z.2.im • (0, Complex.I) := by
    apply Prod.ext <;> apply Complex.ext <;> simp
  conv_rhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]
  simp [coordinate_apply, mul_comm]

end OMA.MDO4.DenseNodes

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem blockMarginal_eq_normSq_det {k : Type*} [Fintype k] [DecidableEq k]
    (U : unitary (Matrix n n ℂ)) (I J : Finset n) (row : k ≃ I) (col : k ≃ J) :
    (∑ σ : Equiv.Perm n, if I.image σ = J then weight U σ else 0) =
      Complex.normSq (U.val.submatrix (fun r => (row r : n)) (fun r => (col r : n))).det := by
  classical
  let W := star U.val
  let A : Matrix n n ℂ := Matrix.of fun p q =>
    if p ∈ I then (if q ∈ J then U.val p q else 0) else U.val p q
  let M : Matrix n n ℂ := Matrix.of fun p q => ∑ t ∈ J, U.val p t * W t q
  let B : Matrix k k ℂ := U.val.submatrix (fun r => (row r : n)) (fun r => (col r : n))
  have hunit : U.val * W = 1 := Unitary.coe_mul_star_self U
  have hmask : A * W = Matrix.of (I.piecewise M.row (1 : Matrix n n ℂ).row) := by
    ext p q
    by_cases hp : p ∈ I
    · simp only [Matrix.mul_apply, A, M, Matrix.of_apply, Finset.piecewise, if_pos hp, ite_mul,
        zero_mul, Matrix.row_apply]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [Matrix.of_apply, Finset.piecewise_eq_of_notMem I _ _ hp, Matrix.row_apply]
      simpa only [Matrix.mul_apply, A, Matrix.of_apply, if_neg hp] using
        congrArg (fun N : Matrix n n ℂ => N p q) hunit
  have hgram : M.submatrix (fun r => (row r : n)) (fun r => (row r : n)) =
      B * B.conjTranspose := by
    ext p q
    simp only [Matrix.submatrix_apply, M, B, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, W, Matrix.star_eq_conjTranspose]
    rw [← Finset.sum_coe_sort]
    exact (col.sum_comp fun t : J => U.val (row p) t * star (U.val (row q) t)).symm
  have hdet : A.det * W.det = (Complex.normSq B.det : ℂ) := by
    rw [← Matrix.det_mul, hmask, Matrix.det_piecewise_one_eq_submatrix_det,
      ← Matrix.det_submatrix_equiv_self row]
    change (M.submatrix (fun r => (row r : n)) (fun r => (row r : n))).det = _
    rw [hgram, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj]
  have hcard : I.card = J.card := by
    rw [← Fintype.card_coe I, ← Fintype.card_coe J]
    exact Fintype.card_congr (row.symm.trans col)
  have himage (σ : Equiv.Perm n) : (∀ p ∈ I, σ p ∈ J) ↔ I.image σ = J := by
    constructor
    · intro h
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        exact h p hp
      · rw [Finset.card_image_of_injective I σ.injective, hcard]
    · intro h p hp
      rw [← h]
      exact Finset.mem_image_of_mem σ hp
  have hsum : A.det * W.det = ∑ σ : Equiv.Perm n,
      if I.image σ = J then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ p, U.val p (σ p)) * W.det
      else 0 := by
    rw [← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply]
    by_cases h : ∀ p ∈ I, σ p ∈ J
    · rw [if_pos ((himage σ).mp h)]
      congr 2
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ I
      · simp [A, hp, h p hp]
      · simp [A, hp]
    · rw [if_neg (mt (himage σ).mpr h)]
      obtain ⟨p, hp⟩ := not_forall.mp h
      obtain ⟨hpI, hpJ⟩ := Classical.not_imp.mp hp
      have hf : (∏ p, A p (σ p)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p) (by simp [A, hpI, hpJ])
      rw [hf, mul_zero, zero_mul]
  simpa only [weight, W, B, Complex.re_sum, apply_ite Complex.re, Complex.zero_re,
    Complex.ofReal_re] using congrArg Complex.re (hsum.symm.trans hdet)

end OMA.MDO4

namespace OMA.MDO4.Repeated

open scoped BigOperators

open DenseNodes

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem fiber_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (p : α → β) (f : β → ℝ) :
    (∑ a, w a * f (p a)) = ∑ b, (∑ a, if p a = b then w a else 0) * f b := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem image_mass_nonnegative (U : unitary (Matrix n n ℂ)) (I J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, if I.image σ = J then weight U σ else 0 := by
  by_cases h : I.card = J.card
  · rw [blockMarginal_eq_normSq_det U I J I.equivFin.symm (Finset.equivFinOfCardEq h.symm).symm]
    exact Complex.normSq_nonneg _
  · have hn (σ : Equiv.Perm n) : I.image σ ≠ J := by
      intro he
      apply h
      simpa only [Finset.card_image_of_injective I σ.injective] using congrArg Finset.card he
    simp [hn]

omit [Fintype n] in
private theorem preimage_mem (σ : Equiv.Perm n) (a : n) (S : Finset n) :
    σ.symm a ∈ S ↔ a ∈ S.image σ := by
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨σ.symm a, h, σ.apply_symm_apply a⟩
  · intro h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    simpa using hr

theorem inverse_cut_nonnegative (U : unitary (Matrix n n ℂ)) (a b : n) (S : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, if σ.symm a ∈ S ∧ σ.symm b ∉ S then weight U σ else 0 := by
  let f (J : Finset n) : ℝ := if a ∈ J ∧ b ∉ J then 1 else 0
  have h : 0 ≤ ∑ σ : Equiv.Perm n, weight U σ * f (S.image σ) := by
    rw [fiber_sum]
    exact Finset.sum_nonneg fun J _ => mul_nonneg (image_mass_nonnegative U S J)
      (by unfold f; split <;> norm_num)
  simpa only [f, ← preimage_mem, mul_ite, mul_one, mul_zero] using h

theorem pospart_nonnegative_of_cut {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (x y : α → β)
    (hcut : ∀ K : Finset β, 0 ≤ ∑ a : α, if x a ∈ K ∧ y a ∉ K then w a else 0)
    (f : β → ℝ) : 0 ≤ ∑ a : α, w a * max 0 (f (x a) - f (y a)) := by
  classical
  have aux (V : Finset ℝ) : ∀ g : β → ℝ, (∀ b, g b ∈ V) →
      0 ≤ ∑ a : α, w a * max 0 (g (x a) - g (y a)) := by
    refine Finset.eraseInduction (p := fun V => ∀ g : β → ℝ, (∀ b, g b ∈ V) →
      0 ≤ ∑ a : α, w a * max 0 (g (x a) - g (y a))) ?_ V
    intro V ih g hg
    by_cases hV : V.Nonempty
    · let m := V.max' hV
      have hm : m ∈ V := V.max'_mem hV
      by_cases hE : (V.erase m).Nonempty
      · let m' := (V.erase m).max' hE
        have hm' : m' ∈ V.erase m := (V.erase m).max'_mem hE
        have hle : m' ≤ m := V.le_max' _ (Finset.mem_of_mem_erase hm')
        have hlt (b : β) (hb : g b ≠ m) : g b ≤ m' :=
          (V.erase m).le_max' _ (Finset.mem_erase.mpr ⟨hb, hg b⟩)
        let lower (b : β) : ℝ := if g b = m then m' else g b
        have hlower (b : β) : lower b ∈ V.erase m := by
          by_cases hb : g b = m
          · simpa [lower, hb] using hm'
          · simpa [lower, hb] using Finset.mem_erase.mpr ⟨hb, hg b⟩
        let K := Finset.univ.filter fun b : β => g b = m
        have term (a : α) : max 0 (g (x a) - g (y a)) =
            max 0 (lower (x a) - lower (y a)) +
              (if x a ∈ K ∧ y a ∉ K then m - m' else 0) := by
          by_cases hx : g (x a) = m <;> by_cases hy : g (y a) = m
          · simp [lower, K, hx, hy]
          · have h := hlt _ hy
            rw [hx]
            simp [lower, K, hx, hy, max_eq_right (sub_nonneg.mpr h),
              max_eq_right (sub_nonneg.mpr (h.trans hle))]
          · have h := hlt _ hx
            rw [hy]
            simp [lower, K, hx, hy, max_eq_left (sub_nonpos.mpr h),
              max_eq_left (sub_nonpos.mpr (h.trans hle))]
          · simp [lower, K, hx, hy]
        have hsum : (∑ a : α, w a * max 0 (g (x a) - g (y a))) =
            (∑ a : α, w a * max 0 (lower (x a) - lower (y a))) +
              (m - m') * ∑ a : α, if x a ∈ K ∧ y a ∉ K then w a else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [term a]
          split_ifs <;> ring
        rw [hsum]
        exact add_nonneg (ih m hm lower hlower) (mul_nonneg (sub_nonneg.mpr hle) (hcut K))
      · have hconst (b : β) : g b = m := by
          by_contra hne
          exact hE ⟨g b, Finset.mem_erase.mpr ⟨hne, hg b⟩⟩
        simp [hconst]
    · have hzero : (∑ a : α, w a * max 0 (g (x a) - g (y a))) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        exact (hV ⟨g (x a), hg (x a)⟩).elim
      simp [hzero]
  exact aux (Finset.univ.image f) f (fun b => Finset.mem_image_of_mem _ (Finset.mem_univ b))

private noncomputable def rowVertex (i j l : n) (x : n → ℂ) : ℂ × ℂ :=
  let P := x i * (1 + x j)
  (P, P * x l)

private def oneNode (a : n) (base u : ℂ) (r : n) : ℂ := if r = a then u else base

private def twoNodes (a b : n) (base u v : ℂ) (r : n) : ℂ :=
  if r = a then u else if r = b then v else base

omit [Fintype n] in
private theorem vertex_exchange (i j l : n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (a b : n) (_hab : a ≠ b) (base u v : ℂ) :
    rowVertex i j l (twoNodes a b base u v) - rowVertex i j l (twoNodes b a base u v) =
      (rowVertex i j l (oneNode a base u) - rowVertex i j l (oneNode a base v)) -
        (rowVertex i j l (oneNode b base u) - rowVertex i j l (oneNode b base v)) := by
  apply Prod.ext <;>
    dsimp only [rowVertex, oneNode, twoNodes, Prod.fst_sub, Prod.snd_sub] <;>
    split_ifs <;> simp_all <;> ring

omit [Fintype n] in
private theorem pair_eq_iff {a b c d : n} (hab : a ≠ b) :
    ({a, b} : Finset n) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset n) := h ▸ (by simp)
    have hb : b ∈ ({c, d} : Finset n) := h ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

omit [Fintype n] in
private theorem inverse_image_iff (σ : Equiv.Perm n) (I J : Finset n) :
    I.image σ.symm = J ↔ J.image σ = I := by
  constructor
  · intro h
    rw [← h, Finset.image_image]
    simp [Function.comp_def]
  · intro h
    rw [← h, Finset.image_image]
    simp [Function.comp_def]

theorem support_of_two_exceptional_columns (U : unitary (Matrix n n ℂ))
    (i j l : n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (c : n → ℂ)
    (β γ : n) (hβγ : β ≠ γ) (base : ℂ) (hbase : ∀ r, r ≠ β → r ≠ γ → c r = base)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) : HasSupport (weight U) i j l c f := by
  classical
  let x (σ : Equiv.Perm n) := σ.symm β
  let y (σ : Equiv.Perm n) := σ.symm γ
  let p (σ : Equiv.Perm n) : Finset n := {x σ, y σ}
  let V (σ : Equiv.Perm n) := f (liftedVertex i j l c σ)
  let H (a b : n) := f (rowVertex i j l (twoNodes a b base (c β) (c γ)))
  let d (a : n) := f (rowVertex i j l (oneNode a base (c β))) -
    f (rowVertex i j l (oneNode a base (c γ)))
  let M (σ : Equiv.Perm n) := max (H (x σ) (y σ)) (H (y σ) (x σ))
  have hxy (σ : Equiv.Perm n) : x σ ≠ y σ := fun h => hβγ (σ.symm.injective h)
  have hV (σ : Equiv.Perm n) : V σ = H (x σ) (y σ) := by
    have hv (r : n) : c (σ r) = twoNodes (x σ) (y σ) base (c β) (c γ) r := by
      simp only [x, y, twoNodes, Equiv.eq_symm_apply]
      split_ifs with hβ hγ
      · rw [hβ]
      · rw [hγ]
      · exact hbase _ hβ hγ
    exact congrArg (fun z : n → ℂ => f (rowVertex i j l z)) (funext hv)
  have hswap (σ : Equiv.Perm n) :
      M σ = max (V σ) (V (Equiv.swap β γ * σ)) := by
    have hx : x (Equiv.swap β γ * σ) = y σ := by
      apply (Equiv.swap β γ * σ).symm_apply_eq.mpr
      simp [Equiv.Perm.mul_apply, y]
    have hy : y (Equiv.swap β γ * σ) = x σ := by
      apply (Equiv.swap β γ * σ).symm_apply_eq.mpr
      simp [Equiv.Perm.mul_apply, x]
    simp only [M, hV, hx, hy]
  have hconst {σ τ : Equiv.Perm n} (he : p σ = p τ) : M σ = M τ := by
    rcases (pair_eq_iff (hxy σ)).mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp [M, hx, hy]
    · simp [M, hx, hy, max_comm]
  have hp (J : Finset n) : 0 ≤ ∑ σ : Equiv.Perm n, if p σ = J then weight U σ else 0 := by
    have h (σ : Equiv.Perm n) : p σ = J ↔ J.image σ = {β, γ} := by
      simpa only [p, x, y, Finset.image_insert, Finset.image_singleton] using
        inverse_image_iff σ {β, γ} J
    simpa only [h] using image_mass_nonnegative U J {β, γ}
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_max_image V Finset.univ_nonempty
  have hmax (σ : Equiv.Perm n) : M σ ≤ V s := by
    rw [hswap]
    exact max_le (hs _ (Finset.mem_univ _)) (hs _ (Finset.mem_univ _))
  let g (J : Finset n) := if h : ∃ σ, p σ = J then V s - M (Classical.choose h) else 0
  have hg (J : Finset n) : 0 ≤ g J := by
    unfold g
    split
    · exact sub_nonneg.mpr (hmax _)
    · exact le_rfl
  have hg_apply (σ : Equiv.Perm n) : g (p σ) = V s - M σ := by
    have h : ∃ τ, p τ = p σ := ⟨σ, rfl⟩
    unfold g
    rw [dif_pos h, hconst (Classical.choose_spec h)]
  have hM_nonneg : 0 ≤ ∑ σ, weight U σ * (V s - M σ) := by
    simp_rw [← hg_apply]
    rw [fiber_sum]
    exact Finset.sum_nonneg fun J _ => mul_nonneg (hp J) (hg J)
  have hmass : (∑ σ, weight U σ) = 1 :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  have hM_le : (∑ σ, weight U σ * M σ) ≤ V s := by
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul, sub_nonneg]
      using hM_nonneg
  have hdiff (σ : Equiv.Perm n) : M σ - V σ = max 0 (d (y σ) - d (x σ)) := by
    have he : H (x σ) (y σ) - H (y σ) (x σ) = d (x σ) - d (y σ) := by
      simpa only [H, d, map_sub] using congrArg f
        (vertex_exchange i j l hij hil hjl (x σ) (y σ) (hxy σ) base (c β) (c γ))
    have he' : H (y σ) (x σ) - H (x σ) (y σ) = d (y σ) - d (x σ) := by linarith
    simp only [M, hV]
    rw [← max_sub_sub_right, sub_self, he']
  have hV_le : (∑ σ, weight U σ * V σ) ≤ ∑ σ, weight U σ * M σ := by
    have hpos := pospart_nonnegative_of_cut (weight U) y x
      (fun S => inverse_cut_nonnegative U γ β S) d
    simpa only [← hdiff, mul_sub, Finset.sum_sub_distrib, sub_nonneg] using hpos
  exact ⟨s, hV_le.trans hM_le⟩

theorem support_of_repeated_nodes (hn : Fintype.card n = 4) (U : unitary (Matrix n n ℂ))
    (i j l : n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (c : n → ℂ)
    (a b : n) (hab : a ≠ b) (he : c a = c b) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    HasSupport (weight U) i j l c f := by
  let S := Finset.univ \ ({a, b} : Finset n)
  have hcard : S.card = 2 := by
    change (Finset.univ \ ({a, b} : Finset n)).card = 2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn,
      Finset.card_pair hab]
  obtain ⟨β, γ, hβγ, hS⟩ := Finset.card_eq_two.mp hcard
  apply support_of_two_exceptional_columns U i j l hij hil hjl c β γ hβγ (c a) _ f
  intro r hβ hγ
  have hr : r ∉ S := by simp [hS, hβ, hγ]
  by_cases ha : r = a
  · rw [ha]
  · have hb : r = b := by simpa [S, ha] using hr
    rw [hb, ← he]

end OMA.MDO4.Repeated

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def blockMass (w : Equiv.Perm n → ℝ) (I J : Finset n) : ℝ :=
  ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0

theorem blockMass_zero_of_card_ne (w : Equiv.Perm n → ℝ) (I J : Finset n)
    (h : I.card ≠ J.card) : blockMass w I J = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  have he : I.image σ ≠ J := by
    intro h'
    exact h ((Finset.card_image_of_injective I σ.injective).symm.trans (congrArg Finset.card h'))
  simp [he]

end OMA.MDO4

namespace OMA.MDO4.SpectralOrbit

open scoped BigOperators Matrix Quaternion

abbrev Perm := Equiv.Perm (Fin 4)

abbrev Unitary4 := unitary (Matrix (Fin 4) (Fin 4) ℂ)

def exceptional (σ : Perm) : ℤ :=
  match _root_.MDO4.Certificate.code σ with
  | 1234 => 2
  | 1243 | 1324 | 1423 | 1432 | 2134 | 2314 | 3214 | 3241 | 4132 | 4231 => 1
  | _ => 0

end OMA.MDO4.SpectralOrbit

namespace OMA.MDO4.SpectralContact

open scoped BigOperators Matrix

open SpectralMatching SpectralOrbit

open RelaxedOrders (permutation)

set_option maxRecDepth 8000 in
noncomputable def value (c : Fin 4 → ℂ) (α β : ℂ) (p : Fin 24) : ℂ :=
  let σ := permutation p
  c (σ 0) * (1 + c (σ 1)) * (α + β * c (σ 2))

set_option maxRecDepth 8000 in
theorem exists_coefficients (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    ∃ α β : ℂ, ∀ (c : Fin 4 → ℂ) (p : Fin 24),
        f (DenseNodes.liftedVertex 0 1 2 c (permutation p)) = (value c α β p).re := by
  refine ⟨⟨f (1,0), -f (Complex.I,0)⟩, ⟨f (0,1), -f (0,Complex.I)⟩, ?_⟩
  intro c p
  rw [← DenseNodes.coordinate_evals f]
  simp [DenseNodes.coordinate_apply, DenseNodes.liftedVertex, value, Complex.mul_re,
    Complex.add_re, Complex.mul_im, Complex.add_im]
  ring

end OMA.MDO4.SpectralContact

namespace OMA.MDO4.BlockGapCoordinates

open scoped BigOperators Matrix

open RelaxedOrders (permutation)

open SpectralMatching (basisIndex)

open SpectralCubic (interpolate)

set_option maxRecDepth 8192 in
def contactIndex : Fin 13 → Fin 24 :=
  ![7, 16, 23, 4, 15, 19, 8, 13, 10, 22, 17, 9, 18]

set_option maxRecDepth 8192 in
def blockSets : Fin 13 → Finset (Fin 4) × Finset (Fin 4) :=
  ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]

set_option maxRecDepth 8192 in
def blockIndicatorInt (I J : Finset (Fin 4)) (p : Fin 24) : ℤ :=
  if I.image (permutation p) = J then 1 else 0

set_option maxRecDepth 8192 in
def exceptionalInt : Fin 24 → ℤ :=
  ![2, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0]

set_option maxRecDepth 8192 in
def ordinaryInt : Fin 13 → Fin 24 → ℤ :=
  ![
    ![1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0],
    ![1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0]]

set_option maxRecDepth 8192 in
def exceptional (p : Fin 24) : ℝ := exceptionalInt p

set_option maxRecDepth 8192 in
def ordinary (i : Fin 13) (p : Fin 24) : ℝ := ordinaryInt i p

set_option maxRecDepth 8192 in
def blockIndicator (I J : Finset (Fin 4)) (p : Fin 24) : ℝ := blockIndicatorInt I J p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem ordinaryInt_eq_blockIndicator (i : Fin 13) (p : Fin 24) :
    ordinaryInt i p = blockIndicatorInt (blockSets i).1 (blockSets i).2 p := by
  revert i p
  decide +kernel

set_option maxRecDepth 8192 in
theorem exceptionalInt_eq_conjugate (p : Fin 24) :
    exceptionalInt p = SpectralOrbit.exceptional
      (Equiv.swap (1 : Fin 4) 2 * permutation p * Equiv.swap (1 : Fin 4) 2) := by
  revert p
  decide +kernel

set_option maxRecDepth 8192 in
private theorem interpolate_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (x : Fin 14 → K) :
    interpolate (fun i => f (x i)) = fun p => f (interpolate x p) := by
  funext p
  fin_cases p <;> simp [interpolate, map_ofNat]

set_option maxRecDepth 8192 in
def interpolation : (Fin 14 → ℝ) →ₗ[ℝ] (Fin 24 → ℝ) where
  toFun := interpolate
  map_add' x y := by
    funext p
    fin_cases p <;> simp [interpolate, Pi.add_apply] <;> ring
  map_smul' r x := by
    funext p
    fin_cases p <;> simp [interpolate, Pi.smul_apply] <;> ring

set_option maxRecDepth 8192 in
def K : Submodule ℝ (Fin 24 → ℝ) := LinearMap.range interpolation

set_option maxRecDepth 8192 in
theorem interpolate_basis {R : Type*} [CommRing R] (x : Fin 14 → R) (i : Fin 14) :
    interpolate x (basisIndex i) = x i := by
  fin_cases i <;> rfl

set_option maxRecDepth 8192 in
private def center {R : Type*} [CommRing R] (g : Fin 24 → R) : R :=
  g 0 - ∑ i, (ordinaryInt i 0 : R) * g (contactIndex i)

set_option maxRecDepth 8192 in
private def doubleReconstruct {R : Type*} [CommRing R] (g : Fin 24 → R) (p : Fin 24) : R :=
  center g * (exceptionalInt p : R) +
    2 * ∑ i, g (contactIndex i) * (ordinaryInt i p : R)

set_option maxRecDepth 8192 in
private def basisVector {R : Type*} [One R] [Zero R] (i j : Fin 14) : R :=
  if i = j then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem doubleReconstruct_int : ∀ i : Fin 14, ∀ p : Fin 24,
    doubleReconstruct (interpolate (basisVector i : Fin 14 → ℤ)) p =
      2 * interpolate (basisVector i : Fin 14 → ℤ) p := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem doubleReconstruct_map {R : Type*} [CommRing R] (g : Fin 24 → ℤ) (p : Fin 24) :
    doubleReconstruct (fun i => (g i : R)) p = ((doubleReconstruct g p : ℤ) : R) := by
  simp [doubleReconstruct, center]

set_option maxRecDepth 8192 in
private def reconstruction : (Fin 24 → ℝ) →ₗ[ℝ] (Fin 24 → ℝ) where
  toFun := doubleReconstruct
  map_add' x y := by
    funext p
    simp only [doubleReconstruct, center, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    funext p
    simp only [doubleReconstruct, center, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hc : (∑ i, (ordinaryInt i 0 : ℝ) * (r * x (contactIndex i))) =
        r * ∑ i, (ordinaryInt i 0 : ℝ) * x (contactIndex i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    have hs : (∑ i, r * x (contactIndex i) * (ordinaryInt i p : ℝ)) =
        r * ∑ i, x (contactIndex i) * (ordinaryInt i p : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hc, hs]
    ring

set_option maxRecDepth 8192 in
private theorem doubleReconstruct_basis (i : Fin 14) :
    reconstruction (interpolation (basisVector i)) =
      (2 : ℝ) • interpolation (basisVector i) := by
  have h := interpolate_map (Int.castRingHom ℝ) (basisVector i : Fin 14 → ℤ)
  have hb : (fun j => ((basisVector i j : ℤ) : ℝ)) = basisVector i := by
    funext j
    by_cases h : i = j <;> simp [basisVector, h]
  change interpolate (fun j => ((basisVector i j : ℤ) : ℝ)) =
    (fun p => ((interpolate (basisVector i : Fin 14 → ℤ) p : ℤ) : ℝ)) at h
  rw [hb] at h
  funext p
  change doubleReconstruct (interpolate (basisVector i : Fin 14 → ℝ)) p =
      2 * interpolate (basisVector i : Fin 14 → ℝ) p
  rw [h, doubleReconstruct_map, doubleReconstruct_int]
  norm_num

set_option maxRecDepth 8192 in
private theorem doubleReconstruct_on_K (g : Fin 24 → ℝ) (hg : g ∈ K) :
    reconstruction g = (2 : ℝ) • g := by
  obtain ⟨x, rfl⟩ := hg
  have hb : (∑ i, x i • (basisVector i : Fin 14 → ℝ)) = x := by
    funext j
    simp [basisVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  rw [← hb]
  simp only [map_sum, map_smul, doubleReconstruct_basis, Finset.smul_sum]
  congr 1
  funext i
  rw [smul_smul, smul_smul, mul_comm]

set_option maxRecDepth 8192 in
noncomputable def exceptionalCoefficient (g : Fin 24 → ℝ) : ℝ := center g / 2

set_option maxRecDepth 8192 in
theorem gap_coordinates (g : Fin 24 → ℝ) (hg : g ∈ K) (p : Fin 24) :
    g p = exceptionalCoefficient g * exceptional p + ∑ i, g (contactIndex i) * ordinary i p := by
  have h := congrFun (doubleReconstruct_on_K g hg) p
  change center g * exceptional p + 2 * (∑ i, g (contactIndex i) * ordinary i p) = 2 * g p at h
  unfold exceptionalCoefficient
  linarith only [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by
  decide +kernel

set_option maxRecDepth 8192 in
noncomputable def expectation (w : SpectralOrbit.Perm → ℝ) :
    (Fin 24 → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ p, g p * w (permutation p)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_assoc, Finset.mul_sum]

set_option maxRecDepth 8192 in
noncomputable def ordinaryCost (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) : ℝ :=
  blockMass w (blockSets i).1 (blockSets i).2

set_option maxRecDepth 8192 in
theorem expectation_blockIndicator (w : SpectralOrbit.Perm → ℝ) (I J : Finset (Fin 4)) :
    expectation w (blockIndicator I J) = blockMass w I J := by
  let e := Equiv.ofBijective permutation permutation_bijective
  simpa [e, expectation, blockIndicator, blockIndicatorInt, blockMass, apply_ite, ite_mul] using
    (Equiv.sum_comp e (fun σ => if I.image σ = J then w σ else 0))

set_option maxRecDepth 8192 in
theorem expectation_ordinary (w : SpectralOrbit.Perm → ℝ) (i : Fin 13) :
    expectation w (ordinary i) = ordinaryCost w i := by
  have h : ordinary i = blockIndicator (blockSets i).1 (blockSets i).2 := by
    funext p
    simp [ordinary, blockIndicator, ordinaryInt_eq_blockIndicator]
  rw [h, expectation_blockIndicator]
  rfl

set_option maxRecDepth 8192 in
theorem ordinaryCost_nonneg (U : SpectralOrbit.Unitary4) (i : Fin 13) :
    0 ≤ ordinaryCost (weight U) i := by
  classical
  let I := (blockSets i).1
  let J := (blockSets i).2
  change 0 ≤ blockMass (weight U) I J
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    rw [show blockMass (weight U) I J = _ from
      blockMarginal_eq_normSq_det U I J (Equiv.refl I) e]
    exact Complex.normSq_nonneg _
  · rw [blockMass_zero_of_card_ne _ _ _ he]

set_option maxRecDepth 8192 in
theorem expectation_gap_coordinates (w : SpectralOrbit.Perm → ℝ) (g : Fin 24 → ℝ) (hg : g ∈ K) :
    expectation w g = exceptionalCoefficient g * expectation w exceptional +
      ∑ i, g (contactIndex i) * ordinaryCost w i := by
  have h : g = exceptionalCoefficient g • exceptional + ∑ i, g (contactIndex i) • ordinary i := by
    funext p
    simpa [Finset.sum_apply] using gap_coordinates g hg p
  calc
    expectation w g = expectation w
        (exceptionalCoefficient g • exceptional + ∑ i, g (contactIndex i) • ordinary i) :=
      congrArg (expectation w) h
    _ = _ := by simp [expectation_ordinary]

set_option maxRecDepth 8192 in
theorem exceptionalCoefficient_pos (w : SpectralOrbit.Perm → ℝ) (g : Fin 24 → ℝ)
    (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p) (hc : ∀ i, 0 ≤ ordinaryCost w i)
    (he : expectation w exceptional < 0) (hf : expectation w g < 0) :
    0 < exceptionalCoefficient g := by
  by_contra! hμ
  have hs : 0 ≤ ∑ i, g (contactIndex i) * ordinaryCost w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hn _) (hc i)
  rw [expectation_gap_coordinates w g hg] at hf
  linarith only [hf, hs, mul_nonneg_of_nonpos_of_nonpos hμ he.le]

set_option maxRecDepth 8192 in
theorem rankTwo_gap_mem_K (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2) (M : ℝ) :
    (fun p => M - (SpectralCubic.products A p).re) ∈ K := by
  refine ⟨fun i => M - (SpectralCubic.coordinates A i).re, ?_⟩
  change interpolate (fun i => M - (SpectralCubic.coordinates A i).re) =
    fun p => M - (SpectralCubic.products A p).re
  rw [← SpectralCubic.interpolate_coordinates_of_rank_le_two A hr]
  funext p
  fin_cases p <;> simp [interpolate, Complex.mul_re] <;> ring

end OMA.MDO4.BlockGapCoordinates

namespace OMA.MDO4.CompactContactConeSupport

open scoped BigOperators NNReal

section Support

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

def Feasible (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (x : V) : Prop :=
  ∀ i ∈ s, 0 ≤ ℓ i x

def Supported (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (r x : V) : Prop :=
  ∀ i ∈ s, 0 < ℓ i r → 0 < ℓ i x

omit [DecidableEq ι] in
theorem span_of_supported {κ : Type*} (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (K : Submodule ℝ V)
    (r : κ → V) (hr : ∀ k, r k ∈ K ∧ Feasible ℓ s (r k))
    (choose : ∀ x ∈ K, Feasible ℓ s x → x ≠ 0 →
      ∃ k, (∃ i ∈ s, 0 < ℓ i (r k)) ∧ Supported ℓ s (r k) x)
    {x : V} (hx : x ∈ K) (h : Feasible ℓ s x) : x ∈ Submodule.span ℝ≥0 (Set.range r) := by
  classical
  let supp (v : V) := s.filter fun i => 0 < ℓ i v
  let C := Submodule.span ℝ≥0 (Set.range r)
  suffices hAux : ∀ n : ℕ, ∀ y ∈ K, Feasible ℓ s y → (supp y).card = n → y ∈ C from
    hAux _ x hx h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hyK hy hn
    by_cases hz : y = 0
    · rw [hz]
      exact C.zero_mem
    obtain ⟨k,⟨i,hi,hpi⟩,hcover⟩ := choose y hyK hy hz
    let ratio (j : ι) := ℓ j y / ℓ j (r k)
    have hnonempty : (supp (r k)).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hpi⟩⟩
    obtain ⟨j,hj,hMin⟩ := Finset.exists_min_image (supp (r k)) ratio hnonempty
    let t := ratio j
    let z := y-t • r k
    have hjs := Finset.mem_filter.mp hj
    have ht : 0 < t := div_pos (hcover j hjs.1 hjs.2) hjs.2
    have hzK : z ∈ K := K.sub_mem hyK (K.smul_mem _ (hr k).1)
    have hzVal (a : ι) : ℓ a z = ℓ a y-t*ℓ a (r k) := by simp [z]
    have hzNonneg : Feasible ℓ s z := by
      intro a ha
      rw [hzVal,sub_nonneg]
      by_cases hp : 0 < ℓ a (r k)
      · exact (le_div_iff₀ hp).mp (hMin a (Finset.mem_filter.mpr ⟨ha,hp⟩))
      · have ha0 : ℓ a (r k) = 0 := le_antisymm (le_of_not_gt hp) ((hr k).2 a ha)
        rw [ha0,mul_zero]
        exact hy a ha
    have hsub : supp z ⊆ supp y := by
      intro a ha
      obtain ⟨haS,haP⟩ := Finset.mem_filter.mp ha
      rw [hzVal] at haP
      exact Finset.mem_filter.mpr ⟨haS,lt_of_le_of_lt (mul_nonneg ht.le ((hr k).2 a haS)) (sub_pos.mp haP)⟩
    have hj0 : ℓ j z = 0 := by
      rw [hzVal,show t = ℓ j y / ℓ j (r k) from rfl,div_mul_cancel₀ _ hjs.2.ne',sub_self]
    have hjmem : j ∈ supp y := Finset.mem_filter.mpr ⟨hjs.1,hcover j hjs.1 hjs.2⟩
    have hjnot : j ∉ supp z := fun hmem => hj0.symm.not_lt (Finset.mem_filter.mp hmem).2
    have hlt : (supp z).card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub,fun he => hjnot (he.symm ▸ hjmem)⟩)
    have hzmem := ih _ hlt z hzK hzNonneg rfl
    have hrmem : r k ∈ C := Submodule.subset_span (Set.mem_range_self k)
    have hm := C.add_mem hzmem (C.smul_mem (⟨t,ht.le⟩ : ℝ≥0) hrmem)
    change z + t • r k ∈ C at hm
    simpa only [z,sub_add_cancel] using hm

variable {κ η : Type*} [Fintype κ]

private theorem positive_summand (a : κ → ℝ) (h : 0 < ∑ j, a j) : ∃ j, 0 < a j := by
  by_contra! hh
  exact (not_lt_of_ge (Finset.sum_nonpos fun j _ => hh j)) h

theorem cut_by_support (ℓ : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) (p : ι) (K : Submodule ℝ V)
    (old : κ → V) (new : η → V)
    (hold : ∀ i, Feasible ℓ s (old i))
    (hspan : ∀ x ∈ K, Feasible ℓ s x → x ∈ Submodule.span ℝ≥0 (Set.range old))
    (hnew : ∀ j, new j ∈ K ∧ Feasible ℓ (insert p s) (new j))
    (hkeep : ∀ i, 0 ≤ ℓ p (old i) → ∃ j, (∃ q ∈ insert p s, 0 < ℓ q (new j)) ∧
      Supported ℓ (insert p s) (new j) (old i))
    (hcross : ∀ a b, 0 < ℓ p (old a) → ℓ p (old b) < 0 →
      ∃ j, (∃ q ∈ insert p s, 0 < ℓ q (new j)) ∧
        ∀ q ∈ insert p s, 0 < ℓ q (new j) → q ∈ s ∧ (0 < ℓ q (old a) ∨ 0 < ℓ q (old b)))
    {x : V} (hx : x ∈ K) (hp : Feasible ℓ (insert p s) x) :
    x ∈ Submodule.span ℝ≥0 (Set.range new) := by
  refine span_of_supported ℓ (insert p s) K new hnew ?_ hx hp
  intro y hyK hy hne
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).mp
    (hspan y hyK fun q hq => hy q (Finset.mem_insert_of_mem hq))
  have hsum (q : ι) : (∑ i, (c i : ℝ)*ℓ q (old i)) = ℓ q y := by
    simpa only [map_sum, NNReal.smul_def, map_smul, smul_eq_mul] using congrArg (ℓ q) hc
  have hsupport (i : κ) (hi : 0 < (c i : ℝ)) : Supported ℓ s (old i) y := by
    intro q hq hn
    rw [← hsum]
    exact (mul_pos hi hn).trans_le (Finset.single_le_sum
      (f := fun j => (c j : ℝ)*ℓ q (old j)) (fun j _ => mul_nonneg (c j).2 (hold j q hq)) (Finset.mem_univ i))
  have split_positive {i : κ} (h : 0 < (c i : ℝ)*ℓ p (old i)) :
      0 < (c i : ℝ) ∧ 0 < ℓ p (old i) := by
    have hn : (c i : ℝ) ≠ 0 := fun he => by rw [he,zero_mul] at h; exact (lt_irrefl _ h)
    have hi := lt_of_le_of_ne (c i).2 hn.symm
    exact ⟨hi,(mul_pos_iff_of_pos_left hi).mp h⟩
  by_cases hP : 0 < ℓ p y
  · obtain ⟨i,hi⟩ := positive_summand _ ((hsum p).symm ▸ hP)
    obtain ⟨hcip,hip⟩ := split_positive hi
    obtain ⟨j,hj,hr⟩ := hkeep i hip.le
    refine ⟨j,hj,?_⟩
    intro q hq hn
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hP
    · exact hsupport i hcip q hqs (hr q hq hn)
  · have hp0 : ℓ p y = 0 := le_antisymm (le_of_not_gt hP) (hy p (Finset.mem_insert_self _ _))
    by_cases hNeg : ∃ i, 0 < (c i : ℝ) ∧ ℓ p (old i) < 0
    · obtain ⟨b,hcb,hbp⟩ := hNeg
      have h0 : ∑ i, (c i : ℝ)*ℓ p (old i) = 0 := (hsum p).trans hp0
      obtain ⟨a,_,hap⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ h0
        ⟨b,Finset.mem_univ b,(mul_neg_of_pos_of_neg hcb hbp).ne⟩
      obtain ⟨hca,hap⟩ := split_positive hap
      obtain ⟨j,hj,hpair⟩ := hcross a b hap hbp
      refine ⟨j,hj,?_⟩
      intro q hq hn
      obtain ⟨hqs,ha | hb⟩ := hpair q hq hn
      · exact hsupport a hca q hqs ha
      · exact hsupport b hcb q hqs hb
    · have hnonneg (i : κ) : 0 ≤ (c i : ℝ)*ℓ p (old i) := by
        by_cases hi : 0 < (c i : ℝ)
        · have hv := le_of_not_gt (fun h => hNeg ⟨i,hi,h⟩)
          exact mul_nonneg hi.le hv
        · have hz := le_antisymm (le_of_not_gt hi) (c i).2
          rw [hz,zero_mul]
      have hci : ∃ i, 0 < (c i : ℝ) := by
        by_contra! hz
        have he (i : κ) : c i = 0 := NNReal.eq (le_antisymm (hz i) (c i).2)
        simp only [he,zero_smul,Finset.sum_const_zero] at hc
        exact hne hc.symm
      obtain ⟨i,hi⟩ := hci
      have hi0 : ℓ p (old i) = 0 := by
        have hh := Finset.single_le_sum (f := fun j => (c j : ℝ)*ℓ p (old j))
          (fun j _ => hnonneg j) (Finset.mem_univ i)
        rw [hsum p,hp0] at hh
        exact (mul_eq_zero.mp (le_antisymm hh (hnonneg i))).resolve_left hi.ne'
      obtain ⟨j,hj,hr⟩ := hkeep i hi0.ge
      refine ⟨j,hj,?_⟩
      intro q hq hn
      have hp' := hr q hq hn
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · rw [hi0] at hp'
        exact (lt_irrefl _ hp').elim
      · exact hsupport i hi q hqs hp'

end Support

end OMA.MDO4.CompactContactConeSupport

namespace OMA.MDO4.CompactContactConeData

open scoped Matrix

abbrev Word := ℕ

def initialCode : Word := 0x6db6d24924924924926d249b49249249249249a69269a49249249224a2924d349249249249b4924926d249249269a49a69269a49249228a48a4d229349249224128a2922926924926da69a4526924d249224949249249249b49228a48a29249249a6928da49a45249248a4d26db49a69249248a49a25248a4d249249a493

def increments : Fin 10 → ℕ × Word := ![
  (6, 0x49b4926d249249249b69a4924924924924d34d349249249249269a49249a69249249349a6d24922524924926d269149a4524924934d2),
  (6, 0x4894922524926d24924d26924924934d249244929249249a69249224a28a2924d26924924924926d249b49249229348a4d24d3492492),
  (12, 0x4924924924926d249b6e369a6926924d249b24948a2924926da49349a6924926924da4936d249249249b4926d24d348a2924d34926d248a2922934924926d269149a69249b4934d24924924924d34934d244929a4934924934d22412922934926d249249249a4936924d2492),
  (12, 0x25328a4d24d269249b25168a49a4926da49324129a4934926d349a24a2924924d269349a4db68a49a4d34926d269229a49369a4926d249249249b4924926d228a48a4d249b49a69249249249269a49a69229268a49a49249a69224949249b4926d249225248a49a4d2692492),
  (12, 0x4932934d24d269249b49169349a4926da49345a4926d269a49a4934924934d249249a4932934926d24d349349a71b69349a4d34926d220929249b4d26934d229269249b6924da6924ca4934d249b49a6924d269349a49249a69249249349a4d26924924d34934d24d3492492),
  (24, 0x6dc4d34d24d269249b44849349a49a8da49345149249269a6da4932524924d36924da49328149a49349371349a28a4924924d36d349a48a4da4934926d349a25249269a4d269349a4934d24924d269349a8db4da49369a4926d248949a4934934d34d22114926a34d26934d24524d249b4d26934d245149a69b4924934d26924da4934924934d204a4924dc6924da69248949349a49a69a69228a4934db49249a69248949249249b6d249228a4924d34934d249245149269a49a6924926924d249249a6924922524926db4924924924934d24d3492492492),
  (27, 0x2524926d249249b49b45a4928da49a69249b45a4924928da6da4936da8d349a4926da4932c249a4934937136a24ca49a4934934d36da4ca49349a49a69a89a28a49249249249b69a4ca49249249b6d269a28a49249b4926d269a49249269a49a69269a24a4d24924d269c49a04a4926d24d349c49a24a4d249b4d28d349a21a4926a37126934d28da6da69249b4934d245a49a69b6d24934d228a4934d24d349b4922524924926d249b49224a4d24d349249b4924926d249249249b4924ca4934d24dc6d24924924924926db6d249225249249b6d26d249224a4d24dc4926d24924926d249b4926d249245a49269a6da692492),
  (23, 0x6d249a4934934d371b6d249349a49a69a8db49249249249249b6db4524d24924d269c4db2926924926924e369b2934927134934d249b4524d24d349249b4d36d24934d24dc6d24d34524d24dc4926d24d34924924d34934d24d32124d271369a4a349329269269a49249b69a6d249a6926a36d269a2926926a34926d269a0526928da4d349c49a2934924927136d349a6d371a4934926d349a0534924dc8d24da6927136d34d249b49a6922934934db6d249a6922926936da4d349b4924524da6d369a49b4922934924d36d34d2492),
  (30, 0x2934926d249249b6a36924db4924d269c4db2934924d36924da69b2926926d24934db49b69a49b8da49a69249b6924d24d349b49b7136924db4dc4926d24d32926924d369351a49369a49b4928da6da4936a36d26d269a49a49329349269a4d26936a20944924dc8d24da89a2934924926d249b69a29349249b6d26d269a2934926db49249269a0928928da4d44dc49a29269269a4d36d349a69a49269a6e36926d269b71249b4d26934d269a4a369b6d24934d229269349a6d24a36922926936e349249a6922926924926d34db4922934934d271349b4926924e36d369a49b49249249b4926d249b49229269249b6d37124922926926db4934d249229349371b4d349249249249b6db492492492),
  (26, 0x49b4924d36924da6dc49a6926d24934db4dc49b49269a4d26936e34934d26d249a69b6a34d269b4926924e369b4d349b7134934d249b49a69349a6d24a36d349a69249b6d37124d349b49371b4d34924d34926d24d369b71a4934d269269a49b49b8da4934da4936d249c6da4934d249b6da8d269a4d269b6a34926d269a49b49a8db69a49269a4926d269a4db8d349a4d349b4927136d349a4dc6d26d24d349349a4d34924d36dc4d26d24926da6dc4934d34d24db8d249b6924da6924926d36e349a69a6924d349c4db6d249a69249a69a6928db4db4924934d34d271b69b4924d269c6da4d349b492)]

def cut : Fin 10 → Fin 24 := ![5,11,14,15,17,19,20,21,22,23]

def labels : Word := 0x11a2489563e5ab9faf52a98bd80c1bcb64ee43c86e5b42570533a7131ac789143824ea00331ed234f922e812021250ea224d212f3869f1044e109a2831632809853c60e832a6ca0c

end OMA.MDO4.CompactContactConeData

namespace OMA.MDO4.CompactContactConeCertificate

open scoped BigOperators NNReal

open BlockGapCoordinates (K interpolation interpolate_basis)

open SpectralMatching (basisIndex)

open CompactContactConeData (Word initialCode increments cut)

open CompactContactConeSupport (Feasible Supported cut_by_support)

private abbrev Space := Fin 24 → ℝ

def entry (r : Word) (i : Fin 24) : ℤ := ((r >>> (3*i.val)) &&& 7 : ℕ) - (2 : ℤ)

private def decode : ℕ → Word → List Word
  | 0, _ => []
  | n+1, r => (r &&& (2^72-1)) :: decode n (r >>> 72)

def cutAt (n : ℕ) : Fin 24 := if h : n < 10 then cut ⟨n,h⟩ else 0

def active : ℕ → Finset (Fin 24)
  | 0 => Finset.univ.image basisIndex
  | n+1 => insert (cutAt n) (active n)

private def extra (n : ℕ) : List Word :=
  if h : n < 10 then let (length,data) := increments ⟨n,h⟩; decode length data else []

def rays : ℕ → List Word
  | 0 => decode 14 initialCode
  | n+1 => ((rays n).filter fun r => decide (0 ≤ entry r (cutAt n))) ++ extra n

def real (r : Word) : Space := fun p => entry r p

def family (n : ℕ) (i : Fin (rays n).length) : Space := real ((rays n).get i)

def eval (i : Fin 24) : Space →ₗ[ℝ] ℝ := LinearMap.proj i

private def inSpace (r : Word) : Bool := (List.finRange 24).all fun p =>
  SpectralCubic.interpolate (fun i => entry r (basisIndex i)) p == entry r p

private def valid (s : Finset (Fin 24)) (r : Word) : Bool :=
  (inSpace r && ((List.finRange 24).all fun p => decide (p ∈ s → 0 ≤ entry r p))) &&
    ((List.finRange 24).any fun p => decide (p ∈ s ∧ 0 < entry r p))

def checkStage (n : ℕ) : Bool := (rays n).all (valid (active n))

private theorem real_in_K (r : Word) (h : inSpace r = true) : real r ∈ K := by
  refine ⟨fun i => real r (basisIndex i),?_⟩
  funext p
  have hcast : interpolation (fun i => real r (basisIndex i)) p =
      ((SpectralCubic.interpolate (K := ℤ) (fun i => entry r (basisIndex i)) p : ℤ) : ℝ) := by
    fin_cases p <;> simp [interpolation,real,SpectralCubic.interpolate]
  rw [hcast]
  exact congrArg (fun z : ℤ => (z : ℝ)) (beq_iff_eq.mp (List.all_eq_true.mp h p (List.mem_finRange p)))

theorem stage_valid (n : ℕ) (h : checkStage n = true) (i : Fin (rays n).length) :
    family n i ∈ K ∧ Feasible eval (active n) (family n i) ∧
      ∃ p ∈ active n, 0 < eval p (family n i) := by
  have hv := List.all_eq_true.mp h _ (List.get_mem (rays n) i)
  simp only [valid,Bool.and_eq_true] at hv
  obtain ⟨⟨hK,hn⟩,hp⟩ := hv
  refine ⟨real_in_K _ hK,fun p hs => ?_,?_⟩
  · have he := (of_decide_eq_true (List.all_eq_true.mp hn p (List.mem_finRange p))) hs
    change 0 ≤ ((entry ((rays n).get i) p : ℤ) : ℝ)
    exact_mod_cast he
  · obtain ⟨p,_,hv⟩ := List.any_eq_true.mp hp
    obtain ⟨hm,hp⟩ := of_decide_eq_true hv
    refine ⟨p,hm,?_⟩
    change 0 < ((entry ((rays n).get i) p : ℤ) : ℝ)
    exact_mod_cast hp

private def mask (s : Finset (Fin 24)) (r : Word) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun p : Fin 24 => decide (p ∈ s ∧ 0 < entry r p))).toNat

private theorem mask_bit (s : Finset (Fin 24)) (r : Word) (p : Fin 24) :
    (mask s r).testBit p.val = true ↔ p ∈ s ∧ 0 < entry r p := by
  have hp : p.val < (List.ofFn fun q : Fin 24 => decide (q ∈ s ∧ 0 < entry r q)).length := by simp
  rw [mask,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem _ _ hp,List.getElem_ofFn]
  simp only [decide_eq_true_eq]

private def contained (x y : ℕ) : Bool := (x &&& y) == x

private theorem contained_bit {x y p : ℕ} (h : contained x y = true) (hp : x.testBit p = true) :
    y.testBit p = true := by
  have he := congrArg (fun z : ℕ => z.testBit p) (beq_iff_eq.mp (show ((x &&& y) == x) = true from h))
  simpa only [Nat.testBit_and,hp,Bool.true_and] using he

private def cached {α : Type*} (k : List ℕ → α) : List ℕ → α
  | [] => k []
  | a::l => match a with
    | 0 => cached (fun t => k (0::t)) l
    | n+1 => cached (fun t => k ((n+1)::t)) l

private theorem cached_eq {α : Type*} (k : List ℕ → α) (l : List ℕ) : cached k l = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih => cases a <;> simp [cached,ih]

private def positive (n : ℕ) := (rays n).filter fun r => decide (0 < entry r (cutAt n))

private def negative (n : ℕ) := (rays n).filter fun r => decide (entry r (cutAt n) < 0)

def checkCross (n : ℕ) : Bool :=
  cached (fun after =>
    cached (fun pos => cached (fun neg => pos.all fun a => neg.all fun b =>
      after.any fun m => contained m (a ||| b)) ((negative n).map (mask (active n))))
      ((positive n).map (mask (active n)))) ((rays (n+1)).map (mask (active (n+1))))

private theorem cross_cover (n : ℕ) (h : checkCross n = true) (a b : Fin (rays n).length)
    (ha : 0 < eval (cutAt n) (family n a)) (hb : eval (cutAt n) (family n b) < 0) :
    ∃ j : Fin (rays (n+1)).length, ∀ q ∈ active (n+1), 0 < eval q (family (n+1) j) →
      q ∈ active n ∧ (0 < eval q (family n a) ∨ 0 < eval q (family n b)) := by
  let u := (rays n).get a
  let v := (rays n).get b
  change (0 : ℝ) < (entry u (cutAt n) : ℝ) at ha
  change (entry v (cutAt n) : ℝ) < 0 at hb
  have hapos : 0 < entry u (cutAt n) := by exact_mod_cast ha
  have hbneg : entry v (cutAt n) < 0 := by exact_mod_cast hb
  have hu : mask (active n) u ∈ (positive n).map (mask (active n)) := List.mem_map.mpr
    ⟨u,List.mem_filter.mpr ⟨List.get_mem _ a,decide_eq_true hapos⟩,rfl⟩
  have hv : mask (active n) v ∈ (negative n).map (mask (active n)) := List.mem_map.mpr
    ⟨v,List.mem_filter.mpr ⟨List.get_mem _ b,decide_eq_true hbneg⟩,rfl⟩
  simp only [checkCross,cached_eq] at h
  have he := List.all_eq_true.mp (List.all_eq_true.mp h _ hu) _ hv
  obtain ⟨m,hm,hset⟩ := List.any_eq_true.mp he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
  subst r
  refine ⟨j,?_⟩
  intro q hq hp
  change (0 : ℝ) < (entry ((rays (n+1)).get j) q : ℝ) at hp
  have hqpos : 0 < entry ((rays (n+1)).get j) q := by exact_mod_cast hp
  have hd := contained_bit hset ((mask_bit _ _ q).mpr ⟨hq,hqpos⟩)
  rw [Nat.testBit_or,Bool.or_eq_true] at hd
  rcases hd with hpos | hneg
  · obtain ⟨hqm,hqp⟩ := (mask_bit _ _ q).mp hpos
    exact ⟨hqm,Or.inl (show (0 : ℝ) < (entry u q : ℝ) from by exact_mod_cast hqp)⟩
  · obtain ⟨hqm,hqp⟩ := (mask_bit _ _ q).mp hneg
    exact ⟨hqm,Or.inr (show (0 : ℝ) < (entry v q : ℝ) from by exact_mod_cast hqp)⟩

private theorem survivor (n : ℕ) (i : Fin (rays n).length) (hp : 0 ≤ eval (cutAt n) (family n i)) :
    ∃ j : Fin (rays (n+1)).length, family (n+1) j = family n i := by
  let r := (rays n).get i
  change (0 : ℝ) ≤ (entry r (cutAt n) : ℝ) at hp
  have he : 0 ≤ entry r (cutAt n) := by exact_mod_cast hp
  have hm : r ∈ rays (n+1) := List.mem_append.mpr (Or.inl
    (List.mem_filter.mpr ⟨List.get_mem _ i,decide_eq_true he⟩))
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
  exact ⟨j,congrArg real hj⟩

theorem cut_sound (n : ℕ) (hBefore : checkStage n = true) (hAfter : checkStage (n+1) = true)
    (hCross : checkCross n = true)
    (hspan : ∀ x ∈ K, Feasible eval (active n) x → x ∈ Submodule.span ℝ≥0 (Set.range (family n)))
    {x : Space} (hx : x ∈ K) (hn : Feasible eval (active (n+1)) x) :
    x ∈ Submodule.span ℝ≥0 (Set.range (family (n+1))) := by
  refine cut_by_support eval (active n) (cutAt n) K (family n) (family (n+1))
    (fun i => (stage_valid n hBefore i).2.1) hspan (fun j => ?_) (fun i hi => ?_) (fun a b ha hb => ?_) hx hn
  · exact ⟨(stage_valid (n+1) hAfter j).1,(stage_valid (n+1) hAfter j).2.1⟩
  · obtain ⟨j,he⟩ := survivor n i hi
    exact ⟨j,(stage_valid (n+1) hAfter j).2.2,fun q _ h => he ▸ h⟩
  · obtain ⟨j,h⟩ := cross_cover n hCross a b ha hb
    exact ⟨j,(stage_valid (n+1) hAfter j).2.2,h⟩

end OMA.MDO4.CompactContactConeCertificate

namespace OMA.MDO4.CompactContactConeChecked

open scoped BigOperators NNReal

open CompactContactConeCertificate (entry rays active real family eval checkStage checkCross cut_sound)

open CompactContactConeSupport (Feasible)

open BlockGapCoordinates (K interpolation interpolate_basis)

open SpectralMatching (basisIndex)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage0 : checkStage 0 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage1 : checkStage 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage2 : checkStage 2 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage3 : checkStage 3 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage4 : checkStage 4 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage5 : checkStage 5 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage6 : checkStage 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage7 : checkStage 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage8 : checkStage 8 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage9 : checkStage 9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stage10 : checkStage 10 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair0 : checkCross 0 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair1 : checkCross 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair2 : checkCross 2 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair3 : checkCross 3 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair4 : checkCross 4 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair5 : checkCross 5 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair6 : checkCross 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair7 : checkCross 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair8 : checkCross 8 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pair9 : checkCross 9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem stages (n : Fin 11) : checkStage n.val = true := by
  fin_cases n
  · exact stage0
  · exact stage1
  · exact stage2
  · exact stage3
  · exact stage4
  · exact stage5
  · exact stage6
  · exact stage7
  · exact stage8
  · exact stage9
  · exact stage10

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pairs (n : Fin 10) : checkCross n.val = true := by
  fin_cases n
  · exact pair0
  · exact pair1
  · exact pair2
  · exact pair3
  · exact pair4
  · exact pair5
  · exact pair6
  · exact pair7
  · exact pair8
  · exact pair9

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem initial_length : (rays 0).length = 14 := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem basis_value (i j : Fin 14) :
    entry ((rays 0).get (Fin.cast initial_length.symm i)) (basisIndex j) = if i = j then 1 else 0 := by
  revert i j
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem initial_generated (x : Fin 24 → ℝ) (hx : x ∈ K) (hn : Feasible eval (active 0) x) :
    x ∈ Submodule.span ℝ≥0 (Set.range (family 0)) := by
  classical
  obtain ⟨v,rfl⟩ := hx
  have hpositive (i : Fin 14) : 0 ≤ v i := by
    have hi := hn (basisIndex i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change 0 ≤ SpectralCubic.interpolate v (basisIndex i) at hi
    rwa [interpolate_basis] at hi
  let I (i : Fin 14) : Fin (rays 0).length := Fin.cast initial_length.symm i
  let D := Submodule.span ℝ≥0 (Set.range (family 0))
  let r (i : Fin 14) := family 0 (I i)
  have hmem (i : Fin 14) : r i ∈ D := Submodule.subset_span (Set.mem_range_self (I i))
  have hK : (∑ i, v i • r i) ∈ K := K.sum_mem fun i _ => K.smul_mem _
    (CompactContactConeCertificate.stage_valid 0 stage0 (I i)).1
  have he : (∑ i, v i • r i) = interpolation v := by
    obtain ⟨w,hw⟩ := hK
    have hWV (j : Fin 14) : w j = v j := by
      have h := congrFun hw (basisIndex j)
      change SpectralCubic.interpolate w (basisIndex j) = _ at h
      rw [interpolate_basis] at h
      rw [h]
      have hb (i : Fin 14) : r i (basisIndex j) = if i = j then 1 else 0 := by
        change (entry ((rays 0).get (Fin.cast initial_length.symm i)) (basisIndex j) : ℝ) = _
        rw [basis_value]
        split <;> norm_num
      simp [hb,mul_ite,Finset.sum_apply]
    rw [← hw,funext hWV]
  rw [← he]
  exact D.sum_mem fun i _ => D.smul_mem (⟨v i,hpositive i⟩ : ℝ≥0) (hmem i)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem generated (n : ℕ) (hn : n ≤ 10) (x : Fin 24 → ℝ) (hx : x ∈ K)
    (h : Feasible eval (active n) x) : x ∈ Submodule.span ℝ≥0 (Set.range (family n)) := by
  induction n generalizing x with
  | zero => exact initial_generated x hx h
  | succ n ih =>
      have hlt : n < 10 := hn
      exact cut_sound n (stages ⟨n,hlt.trans (by decide)⟩) (stages ⟨n+1,Nat.lt_succ_of_le hn⟩)
        (pairs ⟨n,hlt⟩) (ih (Nat.le_of_lt hlt)) hx h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem active_final : active 10 = Finset.univ := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem final_generated (x : Fin 24 → ℝ) (hx : x ∈ K) (hn : ∀ p, 0 ≤ x p) :
    x ∈ Submodule.span ℝ≥0 (Set.range (family 10)) := by
  refine generated 10 (by decide) x hx ?_
  intro p _
  exact hn p

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem final_valid (i : Fin (rays 10).length) (p : Fin 24) : 0 ≤ family 10 i p :=
  (CompactContactConeCertificate.stage_valid 10 stage10 i).2.1 p (active_final.symm ▸ Finset.mem_univ p)

end OMA.MDO4.CompactContactConeChecked

namespace OMA.MDO4.CompactContactCone

open scoped BigOperators NNReal Matrix

open BlockGapCoordinates (K expectation blockIndicator blockIndicatorInt)

open RelaxedOrders (permutation)

open CompactContactConeCertificate (entry rays family)

open CompactContactConeChecked (final_generated final_valid)

abbrev RayIndex := (Fin 4 × Fin 4) ⊕ ((Fin 3 × Fin 6) ⊕ (Fin 24 × Bool))

private def pairSets : Fin 6 → Finset (Fin 4) := ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]

def movedExceptionalInt (center : Fin 24) (plus : Bool) (p : Fin 24) : ℤ :=
  let shifted := (permutation center)⁻¹ * permutation p
  let swap := Equiv.swap (1 : Fin 4) 2
  SpectralOrbit.exceptional (if plus then swap * shifted * swap else shifted)

theorem movedExceptional_canonical_labels (center : Fin 24) (plus : Bool) :
    ∃ left right : SpectralOrbit.Perm, ∀ p q : Fin 24,
      permutation q = left * permutation p * right →
        movedExceptionalInt center plus p = BlockGapCoordinates.exceptionalInt q := by
  let swap := Equiv.swap (1 : Fin 4) 2
  cases plus
  · refine ⟨swap * (permutation center)⁻¹, swap, ?_⟩
    intro p q hq
    rw [BlockGapCoordinates.exceptionalInt_eq_conjugate, hq]
    simp only [movedExceptionalInt, Bool.false_eq_true, if_false]
    congr 1
    ext i
    simp [swap, Equiv.Perm.mul_apply]
  · refine ⟨(permutation center)⁻¹, 1, ?_⟩
    intro p q hq
    rw [BlockGapCoordinates.exceptionalInt_eq_conjugate, hq, mul_one]
    rfl

private def rayInt (i : RayIndex) (p : Fin 24) : ℤ :=
  match i with
  | .inl (r,c) => blockIndicatorInt {r} {c} p
  | .inr (.inl (r,c)) => blockIndicatorInt (pairSets (Fin.castLE (by decide) r)) (pairSets c) p
  | .inr (.inr (center,plus)) => movedExceptionalInt center plus p

private def ray (i : RayIndex) (p : Fin 24) : ℝ := rayInt i p

private def label (i : ℕ) : RayIndex :=
  let z := (CompactContactConeData.labels >>> (7*i)) &&& 127
  if z < 16 then .inl (⟨(z/4)%4,Nat.mod_lt _ (by decide)⟩,⟨z%4,Nat.mod_lt _ (by decide)⟩)
  else if z < 34 then .inr (.inl (⟨((z-16)/6)%3,Nat.mod_lt _ (by decide)⟩,
    ⟨(z-16)%6,Nat.mod_lt _ (by decide)⟩))
  else .inr (.inr (⟨((z-34)/2)%24,Nat.mod_lt _ (by decide)⟩,decide ((z-34)%2=1)))

private def checkLabels : Bool := (rays 10).zipIdx.all fun (r,i) =>
  (List.finRange 24).all fun p => entry r p == rayInt (label i) p

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem labels_valid : checkLabels = true := by decide +kernel

private theorem final_label (i : Fin (rays 10).length) : family 10 i = ray (label i.val) := by
  funext p
  have hm : ((rays 10).get i,i.val) ∈ (rays 10).zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    exact List.getElem?_eq_getElem i.isLt
  have h := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp labels_valid _ hm) p (List.mem_finRange p))
  exact congrArg (fun z : ℤ => (z : ℝ)) h

private theorem nonnegative_block (U : SpectralOrbit.Unitary4) (I J : Finset (Fin 4)) :
    0 ≤ expectation (weight U) (blockIndicator I J) := by
  rw [BlockGapCoordinates.expectation_blockIndicator]
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    rw [show blockMass (weight U) I J = _ from blockMarginal_eq_normSq_det U I J (Equiv.refl I) e]
    exact Complex.normSq_nonneg _
  · rw [blockMass_zero_of_card_ne _ _ _ he]

theorem exists_negative_exceptional (U : SpectralOrbit.Unitary4) (g : Fin 24 → ℝ)
    (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p) (hf : expectation (weight U) g < 0) :
    ∃ center plus, expectation (weight U) (fun p => (movedExceptionalInt center plus p : ℝ)) < 0 ∧
      ∀ p, g p = 0 → movedExceptionalInt center plus p = 0 := by
  classical
  let E := expectation (weight U)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).mp (final_generated g hg hn)
  simp only [NNReal.smul_def] at hc
  have he : (∑ i, (c i : ℝ)*E (family 10 i)) < 0 := by
    change E g < 0 at hf
    rw [← hc,map_sum] at hf
    simpa only [map_smul,smul_eq_mul] using hf
  have hi : ∃ i, (c i : ℝ)*E (family 10 i) < 0 := by
    by_contra! hb
    exact (Finset.sum_nonneg fun i _ => hb i).not_gt he
  obtain ⟨i,hi⟩ := hi
  have hE : E (family 10 i) < 0 := by
    by_contra! hb
    exact (mul_nonneg (c i).2 hb).not_gt hi
  have hci : 0 < (c i : ℝ) := by
    have hne : (c i : ℝ) ≠ 0 := fun hh => by rw [hh,zero_mul] at hi; exact lt_irrefl _ hi
    exact lt_of_le_of_ne (c i).2 hne.symm
  have hzero (p : Fin 24) (hp : g p = 0) : family 10 i p = 0 := by
    have hle := Finset.single_le_sum (f := fun j => (c j : ℝ)*family 10 j p)
      (fun j _ => mul_nonneg (c j).2 (final_valid j p)) (Finset.mem_univ i)
    have hv := congrFun hc p
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp] at hv
    rw [hv] at hle
    exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg hci.le (final_valid i p)))).resolve_left hci.ne'
  rw [final_label i] at hE hzero
  generalize hk : label i.val = k at hE hzero
  rcases k with ⟨r,c⟩ | ⟨r,c⟩ | ⟨center,plus⟩
  · exact False.elim ((nonnegative_block U {r} {c}).not_gt hE)
  · exact False.elim ((nonnegative_block U (pairSets (Fin.castLE (by decide) r)) (pairSets c)).not_gt hE)
  · refine ⟨center,plus,hE,fun p hp => ?_⟩
    have hz : (movedExceptionalInt center plus p : ℝ) = 0 := hzero p hp
    exact_mod_cast hz

end OMA.MDO4.CompactContactCone

namespace OMA.MDO4.BlockGapRelabel

open scoped BigOperators Matrix

open SpectralOrbit (Perm Unitary4)

open RelaxedOrders (permutation)

open BlockGapCoordinates (expectation exceptional exceptionalCoefficient ordinary ordinaryCost)

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def relabelPerm (row col : Perm) : Perm ≃ Perm where
  toFun σ := col * σ * row⁻¹
  invFun σ := col⁻¹ * σ * row
  left_inv σ := by group
  right_inv σ := by group

def relabelUnitary (row col : Perm) (U : Unitary4) : Unitary4 := by
  refine ⟨U.val.submatrix row col, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change U.val.submatrix row col * (star U.val).submatrix col row = 1
  have h : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

theorem prod_submatrix (A : Mat) (row col σ : Perm) :
    (∏ i, (A.submatrix row col) i (σ i)) = ∏ i, A i (relabelPerm row col σ i) := by
  simpa [relabelPerm, Equiv.Perm.mul_apply] using
    Equiv.prod_comp row (fun i => A i ((col * σ * row⁻¹) i))

theorem weight_relabel (U : Unitary4) (row col σ : Perm) :
    weight (relabelUnitary row col U) σ = weight U (relabelPerm row col σ) := by
  have hdet : ((star U.val).submatrix col row).det =
      ((Equiv.Perm.sign col : ℤ) : ℂ) * ((Equiv.Perm.sign row : ℤ) : ℂ) * (star U.val).det := by
    have hsub : (star U.val).submatrix col row =
        ((star U.val).submatrix col id).submatrix id row := rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute]
    ring
  change (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, (U.val.submatrix row col) i (σ i)) *
    ((star U.val).submatrix col row).det).re = _
  rw [hdet, prod_submatrix]
  unfold weight
  simp only [relabelPerm, Equiv.coe_fn_mk, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  congr 1
  ring

set_option maxHeartbeats 12000000 in
private theorem permutation_bijective : Function.Bijective permutation := by decide +kernel

noncomputable def permutationEquiv : Fin 24 ≃ Perm := Equiv.ofBijective permutation permutation_bijective

noncomputable def relabelIndex (row col : Perm) : Fin 24 ≃ Fin 24 :=
  permutationEquiv.trans ((relabelPerm row col).trans permutationEquiv.symm)

@[simp] theorem permutation_relabelIndex (row col : Perm) (p : Fin 24) :
    permutation (relabelIndex row col p) = relabelPerm row col (permutation p) := by
  exact permutationEquiv.apply_symm_apply _

theorem expectation_relabel (U : Unitary4) (row col : Perm) (g : Fin 24 → ℝ) :
    expectation (weight (relabelUnitary row col U)) (g ∘ relabelIndex row col) =
      expectation (weight U) g := by
  change (∑ p, g (relabelIndex row col p) * weight (relabelUnitary row col U) (permutation p)) =
    ∑ p, g p * weight U (permutation p)
  simp only [weight_relabel, ← permutation_relabelIndex]
  exact Equiv.sum_comp (relabelIndex row col) (fun p => g p * weight U (permutation p))

noncomputable def rankTwoGap (A : Mat) (M : ℝ) (p : Fin 24) : ℝ :=
  M - (SpectralCubic.products A p).re

end OMA.MDO4.BlockGapRelabel

namespace OMA.MDO4.CompactRealMatchingSupport

open scoped BigOperators Matrix Topology

open Filter Matrix

open BlockGapCoordinates (K exceptional exceptionalInt ordinaryInt expectation)

open BlockGapRelabel (Mat rankTwoGap relabelPerm relabelIndex relabelUnitary)

open RelaxedOrders (permutation)

open SpectralCubic (coordinates ones)

open SpectralMatching (basisIndex hessian)

open SpectralOrbit (Perm Unitary4)

private def projectionMatrix {R : Type*} [CommRing R] : Matrix (Fin 4) (Fin 14) R :=
  !![0,0,0,0,0,1,-1,0,0,0,0,0,0,0;
     1,-1,-1,1,1,-1,1,1,-1,0,1,0,-1,-1;
     0,0,0,0,0,0,0,1,-1,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,-1,0,0,1]

private def projections {R : Type*} [CommRing R] : (Fin 14 → R) →ₗ[R] (Fin 4 → R) :=
  projectionMatrix.mulVecLin

private theorem projections_ones {R : Type*} [CommRing R] : projections (ones : Fin 14 → R) = 0 := by
  ext i
  fin_cases i <;> simp [projections, projectionMatrix, mulVec, dotProduct, ones, SpectralMatching.sum14]

private theorem projections_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : Fin 14 → R) : projections (f ∘ z) = f ∘ projections z := by
  funext i
  fin_cases i <;>
    simp [projections, projectionMatrix, mulVec, dotProduct, SpectralMatching.sum14]

private def quad {R : Type*} [CommRing R] (z : Fin 14 → R) : R :=
  projections z 0 * projections z 1 + projections z 2 * projections z 3

private theorem quad_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : Fin 14 → R) : quad (f ∘ z) = f (quad z) := by
  simp only [quad, projections_map, Function.comp_apply, map_add, map_mul]

private theorem quad_neg {R : Type*} [CommRing R] (z : Fin 14 → R) : quad (-z) = quad z := by
  simp [quad]

private theorem quad_translate {R : Type*} [CommRing R] (z : Fin 14 → R) (a : R) :
    quad (fun i => z i - a) = quad z := by
  rw [show (fun i => z i - a) = z - a • ones by
    funext i
    simp [ones]]
  simp [quad, projections_ones]

private theorem quad_hessian (z : Fin 14 → ℂ) :
    2 * quad z = (hessian z *ᵥ z) 0 + (hessian z *ᵥ z) 1 := by
  simp [quad, projections, projectionMatrix, hessian, mulVec, dotProduct, SpectralMatching.sum14]
  ring

private theorem quad_coordinates (A : Mat) (hA : A.rank ≤ 2) : quad (coordinates A) = 0 := by
  have h := quad_hessian (coordinates A)
  rw [SpectralCubic.hessian_coordinates_of_rank_le_two A hA] at h
  simpa using h

private theorem continuous_quad : Continuous (quad : (Fin 14 → ℂ) → ℂ) := by
  have h (i : Fin 4) : Continuous (fun z : Fin 14 → ℂ => projections z i) :=
    (continuous_apply i).comp (projections : (Fin 14 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)).continuous_of_finiteDimensional
  exact ((h 0).mul (h 1)).add ((h 2).mul (h 3))

private def blockDirection (i : Fin 13) (j : Fin 14) : ℤ := ordinaryInt i (basisIndex j)

private def blockProjection : Fin 13 → Fin 4 → ℤ :=
  ![0,0,0,![0,1,0,0],0,![1,0,0,0],![1,1,1,-1],
    ![0,1,0,-1],0,0,![1,0,0,-1],![0,0,-1,0],0]

private theorem projected_exceptional :
    projections (exceptionalInt ∘ basisIndex) = ![1,1,0,-1] := by
  decide +kernel

private theorem projected_block : ∀ i : Fin 13, projections (blockDirection i) = blockProjection i := by
  decide +kernel

private theorem projected_gap (μ : ℝ) (x : Fin 13 → ℝ) :
    projections (μ • (Int.castRingHom ℝ ∘ exceptionalInt ∘ basisIndex) +
      ∑ i, x i • (Int.castRingHom ℝ ∘ blockDirection i)) =
      ![μ+x 5+x 6+x 10, μ+x 3+x 6+x 7, x 6-x 11, -μ-x 6-x 7-x 10] := by
  simp_rw [map_add, map_sum, map_smul, projections_map, projected_exceptional, projected_block]
  funext i
  fin_cases i <;>
    simp [blockProjection, Fin.sum_univ_succ, smul_eq_mul] <;> ring

private theorem quad_pos_of_canonical_gap (g : Fin 24 → ℝ) (hg : g ∈ K) (hn : ∀ p, 0 ≤ g p)
    (hμ : 0 < BlockGapCoordinates.exceptionalCoefficient g) : 0 < quad (g ∘ basisIndex) := by
  let μ := BlockGapCoordinates.exceptionalCoefficient g
  let x := fun i => g (BlockGapCoordinates.contactIndex i)
  have hx (i : Fin 13) : 0 ≤ x i := hn _
  have he : g ∘ basisIndex = μ • (Int.castRingHom ℝ ∘ exceptionalInt ∘ basisIndex) +
      ∑ i, x i • (Int.castRingHom ℝ ∘ blockDirection i) := by
    funext j
    simpa [μ, x, blockDirection, exceptional, BlockGapCoordinates.ordinary,
      Finset.sum_apply] using BlockGapCoordinates.gap_coordinates g hg (basisIndex j)
  change 0 < μ at hμ
  have hproj := projected_gap μ x
  rw [quad, he, hproj]
  change 0 < (μ+x 5+x 6+x 10)*(μ+x 3+x 6+x 7)+(x 6-x 11)*(-μ-x 6-x 7-x 10)
  have factor :
      (μ+x 5+x 6+x 10)*(μ+x 3+x 6+x 7)+(x 6-x 11)*(-μ-x 6-x 7-x 10) =
        (μ+x 5+x 10)*(μ+x 3+x 7) + x 6*(μ+x 3+x 5) + x 11*(μ+x 6+x 7+x 10) := by ring
  rw [factor]
  have h3 := hx 3
  have h5 := hx 5
  have h6 := hx 6
  have h7 := hx 7
  have h10 := hx 10
  have h11 := hx 11
  positivity

private def matching (A : Mat) (p : Perm) : ℂ := ∏ i, A i (p i)

private theorem limit_gap_mem {ι : Type*} {L : Filter ι} [L.NeBot]
    (A : ι → Mat) (hA : ∀ t, (A t).rank ≤ 2) (p : Perm) (v : Perm → ℝ)
    (hv : ∀ s, Tendsto (fun t => matching (A t) s - matching (A t) p) L (𝓝 (v s : ℂ)))
    (row col : Perm) :
    (fun j => -v (relabelPerm row col (permutation j))) ∈ K := by
  let B t := (A t).submatrix row col
  let g t := rankTwoGap (B t) (matching (A t) p).re
  have hB (t : ι) : (B t).rank ≤ 2 := by
    simpa only [B, Matrix.rank_submatrix] using hA t
  have hlim : Tendsto g L (𝓝 (fun j => -v (relabelPerm row col (permutation j)))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (Complex.continuous_re.tendsto _).comp (hv (relabelPerm row col (permutation j)))
    simp only [Function.comp_def, Complex.sub_re, Complex.ofReal_re] at h
    convert h.neg using 1
    funext t
    change (matching (A t) p).re - (matching (B t) (permutation j)).re = _
    rw [show matching (B t) (permutation j) = matching (A t) (relabelPerm row col (permutation j)) from
      BlockGapRelabel.prod_submatrix (A t) row col (permutation j)]
    ring
  exact (Submodule.closed_of_finiteDimensional K).mem_of_tendsto hlim
    (Eventually.of_forall fun t => BlockGapCoordinates.rankTwo_gap_mem_K _ (hB t) _)

private theorem limit_quad_zero {ι : Type*} {L : Filter ι} [L.NeBot]
    (A : ι → Mat) (hA : ∀ t, (A t).rank ≤ 2) (p : Perm) (v : Perm → ℝ)
    (hv : ∀ s, Tendsto (fun t => matching (A t) s - matching (A t) p) L (𝓝 (v s : ℂ)))
    (row col : Perm) : quad (fun j => -v (relabelPerm row col (permutation (basisIndex j)))) = 0 := by
  let B t := (A t).submatrix row col
  let h (t : ι) (j : Fin 14) := coordinates (B t) j - matching (A t) p
  let x (j : Fin 14) := v (relabelPerm row col (permutation (basisIndex j)))
  have hh : Tendsto h L (𝓝 (Complex.ofRealHom ∘ x)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto _ L (𝓝 (x j : ℂ))
    simpa only [h, B, x, coordinates, SpectralCubic.products,
      BlockGapRelabel.prod_submatrix, matching]
      using hv (relabelPerm row col (permutation (basisIndex j)))
  have hz (t : ι) : quad (h t) = 0 := by
    rw [quad_translate]
    apply quad_coordinates
    simpa only [B, Matrix.rank_submatrix] using hA t
  have hzero : quad (Complex.ofRealHom ∘ x) = 0 :=
    tendsto_nhds_unique (continuous_quad.continuousAt.tendsto.comp hh)
      (by simpa only [Function.comp_def, hz] using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) L (𝓝 0)))
  change quad (-x) = 0
  rw [quad_neg]
  rw [quad_map] at hzero
  exact Complex.ofReal_injective (by simpa using hzero)

theorem centered_limit_nonpositive {ι : Type*} {L : Filter ι} [L.NeBot]
    (U : Unitary4) (A : ι → Mat) (hA : ∀ t, (A t).rank ≤ 2) (p : Perm)
    (v : Perm → ℝ) (hn : ∀ s, v s ≤ 0)
    (hv : ∀ s, Tendsto (fun t => (∏ i, A t i (s i)) - (∏ i, A t i (p i))) L (𝓝 (v s : ℂ))) :
    (∑ s, weight U s * v s) ≤ 0 := by
  by_contra! hp
  let g (j : Fin 24) := -v (permutation j)
  have hg : g ∈ K := by
    simpa only [g, relabelPerm, Equiv.coe_fn_mk, inv_one, one_mul, mul_one] using
      limit_gap_mem A hA p v hv 1 1
  have hs : expectation (weight U) g = -(∑ s, weight U s * v s) := by
    change (∑ j, -v (permutation j) * weight U (permutation j)) = _
    have hsum := Equiv.sum_comp BlockGapRelabel.permutationEquiv
      (fun s => -v s * weight U s)
    change (∑ j, -v (permutation j) * weight U (permutation j)) = _ at hsum
    rw [hsum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hf : expectation (weight U) g < 0 := hs.symm ▸ neg_lt_zero.mpr hp
  obtain ⟨center, plus, hneg, _⟩ := CompactContactCone.exists_negative_exceptional U g hg
    (fun j => neg_nonneg.mpr (hn (permutation j))) hf
  obtain ⟨left, right, hlabels⟩ := CompactContactCone.movedExceptional_canonical_labels center plus
  let row := right
  let col := left⁻¹
  let e := relabelIndex row col
  let V := relabelUnitary row col U
  have hray : exceptional = (fun j => (CompactContactCone.movedExceptionalInt center plus j : ℝ)) ∘ e := by
    funext j
    have hj : permutation j = left * permutation (e j) * right := by
      rw [show e = relabelIndex row col from rfl, BlockGapRelabel.permutation_relabelIndex]
      change permutation j = left * (left⁻¹ * permutation j * right⁻¹) * right
      group
    change (exceptionalInt j : ℝ) = (CompactContactCone.movedExceptionalInt center plus (e j) : ℝ)
    exact_mod_cast (hlabels (e j) j hj).symm
  let G := g ∘ e
  have he : ∀ j, G j = -v (relabelPerm row col (permutation j)) := by
    intro j
    simp [G, g, e, BlockGapRelabel.permutation_relabelIndex]
  have hGe : G = fun j => -v (relabelPerm row col (permutation j)) := funext he
  have hGK : G ∈ K := hGe ▸ limit_gap_mem A hA p v hv row col
  have hGn (j) : 0 ≤ G j := by rw [he]; exact neg_nonneg.mpr (hn _)
  have hV : expectation (weight V) exceptional < 0 := by rwa [hray, BlockGapRelabel.expectation_relabel]
  have hVG : expectation (weight V) G < 0 := by
    change expectation (weight (relabelUnitary row col U)) (g ∘ relabelIndex row col) < 0
    rwa [BlockGapRelabel.expectation_relabel]
  have hμ := BlockGapCoordinates.exceptionalCoefficient_pos _ G hGK hGn
    (BlockGapCoordinates.ordinaryCost_nonneg V) hV hVG
  have hq := quad_pos_of_canonical_gap G hGK hGn hμ
  rw [hGe, show (fun j => -v (relabelPerm row col (permutation j))) ∘ basisIndex =
    (fun j => -v (relabelPerm row col (permutation (basisIndex j)))) from rfl,
    limit_quad_zero A hA p v hv row col] at hq
  exact (lt_irrefl 0) hq

end OMA.MDO4.CompactRealMatchingSupport

namespace OMA.MDO4.ProductCone

open scoped BigOperators

open Matrix

open RelaxedOrders (permutation)

abbrev Label := Fin 4

abbrev Perm := Equiv.Perm Label

abbrev Mat := Matrix Label Label ℂ

noncomputable def products (A : Mat) (s : Perm) : ℂ := ∏ i, A i (s i)

end OMA.MDO4.ProductCone

namespace OMA.MDO4.HalfPlanePick

open scoped Topology ComplexConjugate

open Set Metric

def right : Set ℂ := {w | 0 < w.re}

private noncomputable def chart (t : ℝ) (z : ℂ) := (t : ℂ)*(1+z)/(1-z)

private theorem chart_denom {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1-z ≠ 0 := by
  intro he
  have hz1 := (sub_eq_zero.mp he).symm
  simpa [hz1] using mem_ball_zero_iff.mp hz

private theorem chart_maps {t : ℝ} (ht : 0 < t) : MapsTo (chart t) (ball 0 1) right := by
  intro z hz
  have hn := mem_ball_zero_iff.mp hz
  have hsq : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have ident : (chart t z).re = t*(1-Complex.normSq z)/Complex.normSq (1-z) := by
    rw [chart,Complex.div_re,← add_div]
    congr 1
    simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  change 0 < (chart t z).re
  rw [ident]
  exact div_pos (mul_pos ht (sub_pos.mpr hsq)) (Complex.normSq_pos.mpr (chart_denom hz))

private theorem norm_relation (b w : ℂ) :
    Complex.normSq (w+conj b) = Complex.normSq (w-b) + 4*w.re*b.re := by
  simp [Complex.normSq_apply]
  ring

private theorem target_denom {b w : ℂ} (hb : 0 < b.re) (hw : 0 < w.re) : w+conj b ≠ 0 := by
  intro he
  have hw' := congrArg Complex.re he
  simp at hw'
  linarith

theorem ray_estimate (F : ℂ → ℂ) (hf : DifferentiableOn ℂ F right)
    (hpos : MapsTo F right right) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Complex.normSq (F x-F t)*(x*t) ≤ (x-t)^2*(F x).re*(F t).re := by
  let b := F (t : ℂ)
  let D := ball (0 : ℂ) 1
  let T (z : ℂ) := F (chart t z)
  let G (z : ℂ) := (T z-b)/(T z+conj b)
  have hb : 0 < b.re := hpos ht
  have hT (z : ℂ) (hz : z ∈ D) : 0 < (T z).re := hpos (chart_maps ht hz)
  have hchart : DifferentiableOn ℂ (chart t) D := by
    have h1 : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) D := by fun_prop
    have h2 : DifferentiableOn ℂ (fun _ : ℂ => (t : ℂ)) D := by fun_prop
    exact (h2.mul (h1.add differentiableOn_id)).div (h1.sub differentiableOn_id)
      (fun z hz => chart_denom hz)
  have hdiff : DifferentiableOn ℂ T D := hf.comp hchart (chart_maps ht)
  have hG : DifferentiableOn ℂ G D := (hdiff.sub_const _).div (hdiff.add_const _)
    (fun z hz => target_denom hb (hT z hz))
  have hball : MapsTo G D (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    change ‖(T z-b)/(T z+conj b)‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (target_denom hb (hT z hz)))]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,norm_relation]
    nlinarith [mul_pos hb (hT z hz)]
  have hbase : G 0 = 0 := by simp [G,T,chart,b]
  let u : ℝ := (x-t)/(x+t)
  have hsum := add_pos hx ht
  have hu : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨(lt_div_iff₀ hsum).mpr (by linarith),(div_lt_iff₀ hsum).mpr (by linarith)⟩
  have hu' : chart t (u : ℂ) = (x : ℂ) := by
    apply (div_eq_iff (chart_denom (mem_ball_zero_iff.mpr hu))).mpr
    dsimp [u]
    push_cast
    have hsum' : (x : ℂ)+t ≠ 0 := by exact_mod_cast hsum.ne'
    field_simp [hsum']
    ring
  have schwarz := Complex.norm_le_norm_of_mapsTo_ball hG hball hbase hu
  change ‖(F (chart t (u : ℂ))-F t)/(F (chart t (u : ℂ))+conj (F t))‖ ≤ ‖(u : ℂ)‖ at schwarz
  rw [hu',← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_div,Complex.normSq_ofReal] at schwarz
  have hw : 0 < (F x).re := hpos hx
  have bound := (div_le_iff₀ (Complex.normSq_pos.mpr (target_denom hb hw))).mp schwarz
  rw [norm_relation] at bound
  dsimp only [u] at bound
  field_simp [hsum.ne'] at bound
  nlinarith only [bound]

end OMA.MDO4.HalfPlanePick

namespace OMA.MDO4.HalfPlaneLimit

open scoped Topology ComplexConjugate

open Filter Set Metric

def Estimate (q : ℝ) (a b : ℂ) : Prop :=
  Complex.normSq (a - (q : ℂ)*b) ≤ (1-q)^2 * a.re * b.re

private theorem estimate_limit {ι : Type*} {L : Filter ι} [L.NeBot]
    {q : ι → ℝ} {a b : ι → ℂ} {r : ℝ} {z w : ℂ}
    (hq : Tendsto q L (𝓝 r)) (ha : Tendsto a L (𝓝 z)) (hb : Tendsto b L (𝓝 w))
    (h : ∀ i, Estimate (q i) (a i) (b i)) : Estimate r z w := by
  unfold Estimate at h ⊢
  apply le_of_tendsto_of_tendsto' (b := L) _ _ h
  · exact Complex.continuous_normSq.continuousAt.tendsto.comp
      (ha.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp hq).mul hb))
  · exact (((tendsto_const_nhds.sub hq).pow 2).mul
      (Complex.continuous_re.continuousAt.tendsto.comp ha)).mul
      (Complex.continuous_re.continuousAt.tendsto.comp hb)

private theorem estimate_norm_bound {a b : ℂ} {q : ℝ} (hq : q ∈ Icc 0 1)
    (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (h : Estimate q a b) : ‖a‖ ≤ 3*‖b‖ := by
  have hq2 : (1-q)^2 ≤ 1 := by nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  have he : ‖a-(q : ℂ)*b‖^2 ≤ ‖a‖*‖b‖ := by
    rw [Complex.sq_norm]
    calc
      _ ≤ (1-q)^2 * a.re * b.re := h
      _ ≤ 1 * a.re * b.re := by gcongr
      _ ≤ ‖a‖*‖b‖ := by
        rw [one_mul]
        exact mul_le_mul ((le_abs_self _).trans (Complex.abs_re_le_norm a))
          ((le_abs_self _).trans (Complex.abs_re_le_norm b)) hb (norm_nonneg _)
  have he2 : 2*‖a-(q : ℂ)*b‖ ≤ ‖a‖+‖b‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
  have hqb : ‖(q : ℂ)*b‖ ≤ ‖b‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hq.2
  have hsum := norm_add_le (a-(q : ℂ)*b) ((q : ℂ)*b)
  rw [sub_add_cancel] at hsum
  linarith

theorem exists_real_subsequence {S : Type*} [Fintype S] (u : ℕ → S → ℂ)
    (hpos : ∀ n s, 0 ≤ (u n s).re)
    (hp : ∀ (n m : ℕ) s, Estimate (((m : ℝ)+1)/((n : ℝ)+1)) (u n s) (u m s)) :
    ∃ (v : S → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ s, 0 ≤ v s) ∧
      ∀ s, Tendsto (fun n => u (φ n) s) atTop (𝓝 (v s : ℂ)) := by
  classical
  let box := {z : S → ℂ | ∀ s, z s ∈ closedBall (0 : ℂ) (3*‖u 0 s‖)}
  have hc : IsCompact box := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hbox (n : ℕ) : u n ∈ box := by
    intro s
    rw [mem_closedBall,dist_zero_right]
    apply estimate_norm_bound (q := ((0 : ℕ) + 1 : ℝ)/((n : ℝ)+1)) _ (hpos n s) (hpos 0 s)
      (hp n 0 s)
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      simp
  obtain ⟨z,_,φ,hφ,hz⟩ := hc.tendsto_subseq hbox
  have hz' (s : S) : Tendsto (fun n => u (φ n) s) atTop (𝓝 (z s)) :=
    (tendsto_pi_nhds.mp hz) s
  have hreal (s : S) : (z s).im = 0 := by
    have hinv : Tendsto (fun n => 1/((φ n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have first (m : ℕ) : Estimate 0 (z s) (u m s) := by
      have hq := (tendsto_const_nhds (x := (m : ℝ)+1)).mul hinv
      apply estimate_limit (a := fun n => u (φ n) s) (b := fun _ => u m s)
        (q := fun n => ((m : ℝ)+1)/((φ n : ℝ)+1)) _ (hz' s) tendsto_const_nhds
        (fun n => hp (φ n) m s)
      simpa [div_eq_mul_inv] using hq
    have last : Estimate 0 (z s) (z s) :=
      estimate_limit (q := fun _ : ℕ => 0) (a := fun _ : ℕ => z s)
        tendsto_const_nhds tendsto_const_nhds (hz' s) (fun n => first (φ n))
    simp only [Estimate,Complex.ofReal_zero,zero_mul,sub_zero,one_pow,one_mul,
      Complex.normSq_apply] at last
    nlinarith [sq_nonneg (z s).im]
  refine ⟨fun s => (z s).re,φ,hφ,?_,?_⟩
  · intro s
    exact ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp (hz' s))
      (fun n => hpos (φ n) s)
  · intro s
    have he : z s = ((z s).re : ℂ) := Complex.ext rfl (hreal s)
    simpa only [← he] using hz' s

def level (n : ℕ) : ℝ := n+1

private theorem level_pos (n : ℕ) : 0 < level n := by unfold level; positivity

private theorem normalized_estimate {a b : ℂ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (h : Complex.normSq (a-b)*(x*t) ≤ (x-t)^2*a.re*b.re) :
    Estimate (t/x) (a/(x : ℂ)) (b/(t : ℂ)) := by
  have he : a/(x : ℂ) - ((t/x : ℝ) : ℂ)*(b/(t : ℂ)) = (a-b)/(x : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hx.ne',Complex.ofReal_ne_zero.mpr ht.ne']
  rw [Estimate,he,Complex.normSq_div,Complex.normSq_ofReal,Complex.div_ofReal_re,
    Complex.div_ofReal_re]
  calc
    _ = (Complex.normSq (a-b)*(x*t))/(x^3*t) := by field_simp [hx.ne',ht.ne']
    _ ≤ ((x-t)^2*a.re*b.re)/(x^3*t) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp [hx.ne',ht.ne']

theorem holomorphic_ray_limit {S : Type*} [Fintype S] (F : S → ℂ → ℂ)
    (hd : ∀ s, DifferentiableOn ℂ (F s) HalfPlanePick.right)
    (hp : ∀ s, MapsTo (F s) HalfPlanePick.right HalfPlanePick.right) :
    ∃ (v : S → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ s, 0 ≤ v s) ∧
      ∀ s, Tendsto (fun n => F s (level (φ n))/(level (φ n) : ℂ)) atTop (𝓝 (v s : ℂ)) := by
  apply exists_real_subsequence (fun n s => F s (level n)/(level n : ℂ))
  · intro n s
    rw [Complex.div_ofReal_re]
    exact div_nonneg (le_of_lt (hp s (level_pos n))) (level_pos n).le
  · intro n m s
    exact normalized_estimate (level_pos n) (level_pos m)
      (HalfPlanePick.ray_estimate (F s) (hd s) (hp s) (level_pos n) (level_pos m))

private noncomputable def scaleFirst (A : ProductCone.Mat) (a : ℂ) : ProductCone.Mat :=
  Matrix.diagonal (fun i => if i = (0 : Fin 4) then a else 1) * A

private theorem scale_products (A : ProductCone.Mat) (a : ℂ) (s : ProductCone.Perm) :
    ProductCone.products (scaleFirst A a) s = a*ProductCone.products A s := by
  simp only [ProductCone.products,scaleFirst,Matrix.diagonal_mul,Finset.prod_mul_distrib]
  simp

theorem half_plane_mean_nonpositive (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (d : ProductCone.Perm → ℂ → ℂ) (p : ProductCone.Perm)
    (hd : ∀ s, DifferentiableOn ℂ (d s) HalfPlanePick.right)
    (hn : ∀ s z, z ∈ HalfPlanePick.right → (d s z).re ≤ 0)
    (hlift : ∀ n : ℕ, ∃ A : ProductCone.Mat, A.rank ≤ 2 ∧
      ∀ s, ProductCone.products A s - ProductCone.products A p = d s (level n))
    (m : ℝ) (hm : Tendsto (fun n => ∑ s, weight U s * (d s (level n)).re / level n)
      atTop (𝓝 m)) : m ≤ 0 := by
  let F s z := 1-d s z
  have hF (s) : DifferentiableOn ℂ (F s) HalfPlanePick.right := (hd s).const_sub _
  have hp (s) : MapsTo (F s) HalfPlanePick.right HalfPlanePick.right := by
    intro z hz
    change 0 < (1-d s z).re
    simp only [Complex.sub_re,Complex.one_re]
    linarith [hn s z hz]
  obtain ⟨v,φ,hφ,hv,hlim⟩ := holomorphic_ray_limit F hF hp
  have hr : Tendsto (fun n => 1/(level (φ n) : ℂ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa [level,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have hnorm (s) : Tendsto (fun n => d s (level (φ n))/(level (φ n) : ℂ)) atTop
      (𝓝 ((-v s : ℝ) : ℂ)) := by
    simpa only [F,← sub_div,sub_sub_cancel,zero_sub,Complex.ofReal_neg]
      using hr.sub (hlim s)
  choose A hA he using hlift
  let B n := scaleFirst (A (φ n)) (level (φ n) : ℂ)⁻¹
  have hB n : (B n).rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans (hA _)
  have hcenter (s) : Tendsto (fun n => ProductCone.products (B n) s - ProductCone.products (B n) p)
      atTop (𝓝 ((-v s : ℝ) : ℂ)) := by
    simpa only [B,scale_products,← mul_sub,he,div_eq_inv_mul] using hnorm s
  have hnonpos := CompactRealMatchingSupport.centered_limit_nonpositive U B hB p (fun s => -v s)
    (fun s => neg_nonpos.mpr (hv s)) hcenter
  have hmean : Tendsto (fun n => ∑ s, weight U s * (d s (level (φ n))).re / level (φ n))
      atTop (𝓝 (∑ s, weight U s * (-v s))) := by
    apply tendsto_finsetSum
    intro s _
    have h := tendsto_const_nhds (x := weight U s) |>.mul
      (Complex.continuous_re.continuousAt.tendsto.comp (hnorm s))
    simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.ofReal_re,mul_div_assoc] using h
  exact (tendsto_nhds_unique (hm.comp hφ.tendsto_atTop) hmean).le.trans hnonpos

end OMA.MDO4.HalfPlaneLimit

namespace OMA.MDO4.ContactGrowth

open scoped BigOperators Topology

open Set Filter ProductCone MvPolynomial

abbrev Params := Fin 6 → ℂ

abbrev Poly := MvPolynomial (Fin 6) ℂ

def nodeIndex (i : Fin 4) : Fin 6 := i.castLE (by decide)

noncomputable def matching (s : ProductCone.Perm) : Poly :=
  X (nodeIndex (s 0)) * (1 + X (nodeIndex (s 1))) * (X 4 + X 5 * X (nodeIndex (s 2)))

noncomputable def centered (p s : ProductCone.Perm) : Poly := matching s-matching p

noncomputable def excess (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm) : Poly :=
  ∑ s, C (weight U s : ℂ) * centered p s

theorem eval_matching (x : Params) (s : ProductCone.Perm) :
    aeval x (matching s) = ContactFiber.matchingScore (x ∘ nodeIndex) (x 4) (x 5) s := by
  simp [matching,ContactFiber.matchingScore,ContactFiber.value]

theorem eval_excess (x : Params) (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm) :
    (aeval x (excess U p)).re = ∑ s, weight U s * (aeval x (centered p s)).re := by
  simp [excess,Complex.mul_re]

theorem matching_realization (x : Params) : ∃ A : Mat, A.rank ≤ 2 ∧
    ∀ s : ProductCone.Perm, products A s = aeval x (matching s) := by
  let L : Matrix Label (Fin 2) ℂ := !![0,1; 1,1; x 4,x 5; 1,0]
  let R : Matrix (Fin 2) Label ℂ := Matrix.of ![fun _ => 1,x ∘ nodeIndex]
  let A : Mat := Matrix.of ![x ∘ nodeIndex,fun i => 1+x (nodeIndex i),
    fun i => x 4+x 5*x (nodeIndex i),fun _ => 1]
  have hA : A = L*R := by
    ext i j
    fin_cases i <;> simp [A,L,R,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨A,hA ▸ (Matrix.rank_mul_le_left L R).trans L.rank_le_width,?_⟩
  intro s
  rw [products,Fin.prod_univ_four,eval_matching]
  change (_*_*_*1 : ℂ) = _
  rw [mul_one]
  rfl

theorem centered_separates (x : Params) (p : ProductCone.Perm)
    (hc : Function.Injective (x ∘ nodeIndex)) (hf : x 4 ≠ 0 ∨ x 5 ≠ 0)
    (y : Params) (h : ∀ s, aeval y (centered p s) = aeval x (centered p s)) : y = x := by
  have he := ContactFiber.matching_differences_determine_spectrum (x ∘ nodeIndex)
    (y ∘ nodeIndex) hc (x 4) (x 5) (y 4) (y 5) hf (fun s t => by
      have hs := h s
      have ht := h t
      simp only [centered,map_sub,eval_matching] at hs ht
      linear_combination ht-hs)
  obtain ⟨he,ha,hb⟩ := he
  funext i
  fin_cases i
  · exact (congrFun he 0).symm
  · exact (congrFun he 1).symm
  · exact (congrFun he 2).symm
  · exact (congrFun he 3).symm
  · exact ha.symm
  · exact hb.symm

noncomputable def height (p s : ProductCone.Perm) (x : Params) := (aeval x (centered p s)).re

private theorem chart_functional (x : Params) (s : ProductCone.Perm) :
    DenseNodes.coordinateFunctional ![(x 4).re,-(x 4).im,(x 5).re,-(x 5).im]
        (DenseNodes.liftedVertex 0 1 2 (x ∘ nodeIndex) s) = (aeval x (matching s)).re := by
  let P := x (nodeIndex (s 0)) * (1+x (nodeIndex (s 1)))
  let Q := P*x (nodeIndex (s 2))
  have he : aeval x (matching s) = x 4*P+x 5*Q := by
    rw [eval_matching]
    change P*(x 4+x 5*x (nodeIndex (s 2))) = _
    dsimp only [Q]
    ring
  change DenseNodes.coordinateFunctional _ (P,Q) = _
  rw [DenseNodes.coordinate_apply,he]
  simp [Complex.add_re,Complex.mul_re]
  ring

theorem regular_of_failure (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm)
    (x : Params) (hn : ∀ s, height p s x ≤ 0) (hp : 0 < (aeval x (excess U p)).re) :
    Function.Injective (x ∘ nodeIndex) ∧ (x 4 ≠ 0 ∨ x 5 ≠ 0) := by
  have hm : ∑ s, weight U s = 1 :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  have hstrict := hp
  simp only [eval_excess,centered,map_sub,Complex.sub_re,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,hm,one_mul,sub_pos] at hstrict
  constructor
  · intro i j he
    by_contra hij
    obtain ⟨s,hs⟩ := Repeated.support_of_repeated_nodes (by decide : Fintype.card Label = 4)
      U 0 1 2 (by decide) (by decide) (by decide) (x ∘ nodeIndex) i j hij he
      (DenseNodes.coordinateFunctional ![(x 4).re,-(x 4).im,(x 5).re,-(x 5).im])
    simp only [chart_functional] at hs
    have hmax := hn s
    simp only [height,centered,map_sub,Complex.sub_re,sub_nonpos] at hmax
    exact (not_lt_of_ge (hs.trans hmax)) hstrict
  · by_contra! he
    simp [eval_matching,ContactFiber.matchingScore,ContactFiber.value,he.1,he.2] at hstrict

private theorem continuous_height (p s : ProductCone.Perm) : Continuous (height p s) := by
  change Continuous (fun x : Params => (aeval x (centered p s)).re)
  simp only [centered,map_sub,eval_matching,ContactFiber.matchingScore,ContactFiber.value,
    Function.comp_apply]
  fun_prop

noncomputable def contacts (p : ProductCone.Perm) (x : Params) : Finset ProductCone.Perm := by
  classical
  exact Finset.univ.filter fun s => height p s x = 0

@[simp] theorem mem_contacts (p s : ProductCone.Perm) (x : Params) :
    s ∈ contacts p x ↔ height p s x = 0 := by classical simp [contacts]

theorem gain_on_preconnected_fiber (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm)
    (x : Params) (Y : Set Params) (hY : IsPreconnected Y) (hx : x ∈ Y)
    (hmax : ∀ s, height p s x ≤ 0)
    (hfixed : ∀ y ∈ Y, ∀ s ∈ contacts p x, height p s y = 0)
    (hpos : ∀ y ∈ Y, 0 < (aeval y (excess U p)).re)
    (hout : ∃ b ∈ Y, ∃ s ∉ contacts p x, 0 ≤ height p s b) :
    ∃ y ∈ Y, (∀ s, height p s y ≤ 0) ∧ 0 < (aeval y (excess U p)).re ∧
      contacts p x ⊂ contacts p y := by
  classical
  obtain ⟨b,hb,i,hi,hip⟩ := hout
  let S := (contacts p x)ᶜ
  have hS : S.Nonempty := ⟨i,Finset.mem_compl.mpr hi⟩
  let F (z : Params) := S.sup' hS fun s => height p s z
  have hc : ContinuousOn F Y := ContinuousOn.finset_sup'_apply hS
    (fun s _ => (continuous_height p s).continuousOn)
  have ha : F x ≤ 0 := Finset.sup'_le _ _ fun s _ => hmax s
  have hb' : 0 ≤ F b := hip.trans (Finset.le_sup' (s := S) (fun s => height p s b)
    (Finset.mem_compl.mpr hi))
  obtain ⟨y,hy,he⟩ := hY.intermediate_value₂ hx hb hc
    (continuousOn_const (c := (0 : ℝ))) ha hb'
  have upper (s) (hs : s ∈ S) : height p s y ≤ 0 :=
    (Finset.le_sup' (s := S) (fun j => height p j y) hs).trans_eq he
  obtain ⟨j,hj,heq⟩ := S.exists_mem_eq_sup' hS (fun s => height p s y)
  have hold : contacts p x ⊆ contacts p y := fun s hs => (mem_contacts p _ _).mpr (hfixed y hy s hs)
  refine ⟨y,hy,?_,hpos y hy,hold,?_⟩
  · intro s
    by_cases hs : s ∈ contacts p x
    · exact (hfixed y hy s hs).le
    · exact upper s (Finset.mem_compl.mpr hs)
  · intro hback
    exact Finset.mem_compl.mp hj (hback ((mem_contacts p _ _).mpr (heq.symm.trans he)))

theorem positive_height_on_sheet (U : unitary (Matrix Label Label ℂ)) (p : ProductCone.Perm)
    (y : ℂ → Params) (R : ℝ)
    (hd : ∀ i, DifferentiableOn ℂ (fun z => y z i) HalfPlanePick.right)
    (hbase : ∀ z ∈ HalfPlanePick.right, aeval (y z) (excess U p) = (R : ℂ)+z) :
    ∃ z ∈ HalfPlanePick.right, ∃ s, 0 < height p s (y z) := by
  by_contra! h
  let d s z := aeval (y z) (centered p s)
  have hd' (s) : DifferentiableOn ℂ (d s) HalfPlanePick.right := by
    change DifferentiableOn ℂ (fun z => aeval (y z) (centered p s)) _
    simp only [centered,map_sub,eval_matching,ContactFiber.matchingScore,ContactFiber.value,
      Function.comp_apply]
    fun_prop (disch := exact hd _)
  have hn (s z) (hz : z ∈ HalfPlanePick.right) : (d s z).re ≤ 0 := h z hz s
  have hlift (n : ℕ) : ∃ A : Mat, A.rank ≤ 2 ∧
      ∀ s, products A s-products A p = d s (HalfPlaneLimit.level n) := by
    obtain ⟨A,hA,he⟩ := matching_realization (y (HalfPlaneLimit.level n))
    exact ⟨A,hA,fun s => by simp [d,centered,he]⟩
  have hm (n : ℕ) : (∑ s, weight U s * (d s (HalfPlaneLimit.level n)).re / HalfPlaneLimit.level n) =
      1 + R * (1/((n : ℝ)+1)) := by
    have hz : (HalfPlaneLimit.level n : ℂ) ∈ HalfPlanePick.right :=
      show 0 < (n : ℝ)+1 by positivity
    dsimp only [d]
    rw [← Finset.sum_div,← eval_excess,hbase _ hz]
    simp only [HalfPlaneLimit.level,Complex.add_re,Complex.ofReal_re]
    field_simp
    ring
  have lim : Filter.Tendsto (fun n => ∑ s, weight U s * (d s (HalfPlaneLimit.level n)).re /
      HalfPlaneLimit.level n) Filter.atTop (𝓝 1) := by
    simp_rw [hm]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := R)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  have himp := HalfPlaneLimit.half_plane_mean_nonpositive U d p hd' hn hlift 1 lim
  linarith

theorem reach_seven {X I : Type*} (S : X → Finset I) (bad : X → Prop)
    (grow : ∀ x, bad x → (S x).card < 7 → ∃ y, bad y ∧ S x ⊂ S y)
    (start : ∃ x, bad x) : ∃ y, bad y ∧ 7 ≤ (S y).card := by
  obtain ⟨x,hx⟩ := start
  suffices aux : ∀ k x, 7-(S x).card = k → bad x → ∃ y, bad y ∧ 7 ≤ (S y).card by
    exact aux _ x rfl hx
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hk hz
    by_cases hseven : 7 ≤ (S z).card
    · exact ⟨z,hz,hseven⟩
    obtain ⟨y,hy,hs⟩ := grow z hz (by omega)
    have hc := Finset.card_lt_card hs
    exact ih _ (by omega : 7-(S y).card < k) y rfl hy

end OMA.MDO4.ContactGrowth

namespace OMA.MDO4.CurveContactGrowth

open ContactContinuation ContactGrowth MvPolynomial ProductCone Set

open scoped ContDiff Topology

private theorem continuous_eval (g : Poly) : Continuous fun x : Params => aeval x g := by
  induction g using MvPolynomial.induction_on with
  | C k => simpa only [aeval_C, Algebra.algebraMap_self_apply] using
      (continuous_const : Continuous fun _ : Params => k)
  | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
  | mul_X g i hg => simpa only [map_mul, aeval_X, Pi.mul_def] using hg.mul (continuous_apply i)

private theorem nonconstant_pullback {Q : Ideal Poly} [Q.IsPrime] (f : Poly)
    (hf : ∀ t : ℂ, f - C t ∉ Q) (d : Polynomial ℂ) (hd : d ≠ 0) :
    Polynomial.aeval f d ∉ Q := by
  intro h
  have hmk := Ideal.Quotient.eq_zero_iff_mem.mpr h
  change (Ideal.Quotient.mkₐ ℂ Q) (Polynomial.aeval f d) = 0 at hmk
  rw [← Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ Q)] at hmk
  exact hd ((injective_iff_map_eq_zero _).mp (injective_parameter_of_nonconstant Q f hf) _ hmk)

private theorem nearby_good_point {Q : Ideal Poly} [Q.IsPrime] (hQ : ringKrullDim (Poly ⧸ Q) = 1)
    (parameter : Polynomial ℂ →ₐ[ℂ] (Poly ⧸ Q))
    (param_inj : Function.Injective parameter) (param_fin : parameter.Finite)
    {U : unitary Mat} {p : Perm} {x : Params} (hx : x ∈ zeroLocus ℂ Q)
    (hmax : ∀ s, height p s x ≤ 0) (hpos : 0 < (aeval x (excess U p)).re)
    (g : Poly) (hg : g ∉ Q) :
    ∃ y ∈ zeroLocus ℂ Q, aeval y g ≠ 0 ∧ 0 < (aeval y (excess U p)).re ∧
      ∀ s ∉ contacts p x, height p s y < 0 := by
  classical
  let W : Set Params := {y | 0 < (aeval y (excess U p)).re} ∩
    ⋂ s : {s : Perm // s ∉ contacts p x}, {y | height p s.val y < 0}
  have hW : IsOpen W := (isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_eval (excess U p)))).inter
      (isOpen_iInter_of_finite fun s => isOpen_lt
        (Complex.continuous_re.comp (continuous_eval (centered p s.val))) continuous_const)
  have hxW : x ∈ W := ⟨hpos, mem_iInter.mpr fun s =>
    lt_of_le_of_ne (hmax s.val) (fun h => s.property ((mem_contacts _ _ _).mpr h))⟩
  obtain ⟨y, ⟨hyW, hyQ, hyg⟩⟩ :=
    mem_closure_iff.mp (AffineCurveDensity.good_points_dense_curve_of_parameter Q hQ
      parameter param_inj param_fin g hg x hx) W hW hxW
  exact ⟨y, hyQ, hyg, hyW.1, fun s hs => mem_iInter.mp hyW.2 ⟨s, hs⟩⟩

private theorem gain_on_curve {Q : Ideal Poly} [Q.IsPrime] (hQ : ringKrullDim (Poly ⧸ Q) = 1)
    (parameter : Polynomial ℂ →ₐ[ℂ] (Poly ⧸ Q))
    (param_inj : Function.Injective parameter) (param_fin : parameter.Finite)
    (U : unitary Mat) (p : Perm) (x : Params) (hx : x ∈ zeroLocus ℂ Q)
    (hmax : ∀ s, height p s x ≤ 0) (hpos : 0 < (aeval x (excess U p)).re)
    (hfixed : ∀ y ∈ zeroLocus ℂ Q, ∀ s ∈ contacts p x, height p s y = 0)
    (f : Poly) (hf : ∀ t : ℂ, f - C t ∉ Q)
    (hmode : f = excess U p ∨ ∃ s, f = centered p s ∧
      ∀ y ∈ zeroLocus ℂ Q, aeval y (excess U p) = aeval x (excess U p)) :
    ∃ y, (∀ s, height p s y ≤ 0) ∧ 0 < (aeval y (excess U p)).re ∧
      contacts p x ⊂ contacts p y := by
  classical
  obtain ⟨a, P, d, N, hP, hsep, hd, hforward, hback⟩ :=
    exists_plane_model_of_curve Q hQ.le f hf
  obtain ⟨g, hg, hgsimple⟩ := exists_simple_parameters_of_separable P hsep
  let D := d * g
  have hD : D ≠ 0 := mul_ne_zero hd hg
  let S : Set ℂ := {t | D.eval t = 0}
  have hS : S.Finite := Polynomial.finite_setOfPred_isRoot hD
  let V : Set ℂ := (if f = excess U p then HalfPlanePick.right else univ) \ S
  have hVpath : IsPathConnected V := by
    by_cases h : f = excess U p
    · simpa [V, h, HalfPlanePick.right] using isPathConnected_rightHalfPlane_sdiff hS
    · have hrank : 1 < Module.rank ℝ ℂ := by simp
      simpa [V, h, compl_eq_univ_sdiff] using
        Set.Countable.isPathConnected_compl_of_one_lt_rank hrank hS.countable
  have hgood {t : ℂ} (ht : t ∈ V) : d.eval t ≠ 0 ∧ g.eval t ≠ 0 := by
    have h : D.eval t ≠ 0 := ht.2
    rw [show D = d * g from rfl, Polynomial.eval_mul, mul_ne_zero_iff] at h
    exact h
  have hsimple (t : ℂ) (ht : t ∈ V) (z : ℂ) (hz : (specializePolynomial P t).eval z = 0) :
      (specializePolynomial P t).derivative.eval z ≠ 0 :=
    hgsimple t (hgood ht).2 z hz
  let E := rootLocus P
  let π : E → ℂ := rootProjection P
  let T : Set E := π ⁻¹' V
  let recover (e : E) : Params := fun i =>
    (specializePolynomial (N i) e.val.1).eval e.val.2 / d.eval e.val.1
  have hcover : IsCoveringMapOn π V := isCoveringMapOn_rootProjection P hP V hsimple
  have hrec (e : E) (he : e ∈ T) :
      recover e ∈ zeroLocus ℂ Q ∧ aeval (recover e) f = π e :=
    (hback _ _ e.property (hgood he).1).imp_right And.left
  have hrec_cont : ContinuousOn recover T := by
    apply continuousOn_pi.mpr
    intro i
    exact (((contDiff_eval_pair (N i)).continuous.comp continuous_subtype_val).continuousOn).div
      ((d.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn)
      (fun e he => (hgood he).1)
  have hDbad : Polynomial.aeval f D ∉ Q := nonconstant_pullback f hf D hD
  obtain ⟨y, hy, hyD, hypos, hyneg⟩ := nearby_good_point hQ parameter param_inj param_fin hx hmax hpos _ hDbad
  have hyt : aeval y f ∈ V := by
    constructor
    · by_cases h : f = excess U p
      · simpa [h, HalfPlanePick.right] using hypos
      · simp [h]
    · rw [← Polynomial.aeval_algHom_apply (aeval y)] at hyD
      exact hyD
  let e₀ : E := ⟨(aeval y f, aeval y a), (hforward y hy).1⟩
  have he₀ : e₀ ∈ T := hyt
  have hrec₀ : recover e₀ = y := by
    ext i
    apply (div_eq_iff (hgood hyt).1).mpr
    simpa [mul_comm, e₀, recover] using (hforward y hy).2 i
  let B := pathComponentIn T e₀
  have hB : B ⊆ T := pathComponentIn_subset
  let Y := recover '' B
  have hY : IsPreconnected Y :=
    (isPathConnected_pathComponentIn he₀).isConnected.isPreconnected.image _ (hrec_cont.mono hB)
  have hyY : y ∈ Y := ⟨e₀, mem_pathComponentIn_self he₀, hrec₀⟩
  have hYQ : Y ⊆ zeroLocus ℂ Q := by
    rintro z ⟨e, he, rfl⟩
    exact (hrec e (hB he)).1
  have hYpos : ∀ z ∈ Y, 0 < (aeval z (excess U p)).re := by
    rintro z ⟨e, he, rfl⟩
    have h := hB he
    rcases hmode with hL | ⟨_, _, hL⟩
    · rw [← hL, (hrec e h).2]
      have heV : π e ∈ V := h
      simpa [V, hL, HalfPlanePick.right] using heV.1
    · rwa [hL (recover e) (hrec e h).1]
  have hy_contact : contacts p y = contacts p x := by
    ext s
    exact ⟨fun hs => by
      by_contra hsx
      exact (ne_of_lt (hyneg s hsx)) ((mem_contacts p s y).mp hs),
      fun hs => (mem_contacts p s y).mpr (hfixed y hy s hs)⟩
  have hYfix (z : Params) (hz : z ∈ Y) (s : Perm) (hs : s ∈ contacts p y) :
      height p s z = 0 := hfixed z (hYQ hz) s (hy_contact ▸ hs)
  obtain ⟨R₀, hR₀⟩ := (hS.image Complex.re).bddAbove
  let R := max R₀ 0
  have hRneg : ∀ t ∈ S, t.re ≤ R := fun t ht =>
    (hR₀ (mem_image_of_mem Complex.re ht)).trans (le_max_left _ _)
  have hRzero : 0 ≤ R := le_max_right _ _
  let W : Set ℂ := {z | R < z.re}
  have hWV : W ⊆ V := by
    intro t ht
    refine ⟨?_, fun htS => (not_lt_of_ge (hRneg t htS)) ht⟩
    by_cases h : f = excess U p
    · simpa [h, HalfPlanePick.right] using hRzero.trans_lt ht
    · simp [h]
  let t₁ : ℂ := (R + 1 : ℝ)
  have ht₁ : t₁ ∈ W := by change R < ((R + 1 : ℝ) : ℂ).re; simp
  obtain ⟨e₁, he₁, he₁B⟩ := exists_joined_of_isPathConnected π hVpath hcover he₀ (hWV ht₁)
  have he₁W : π e₁ ∈ W := he₁ ▸ ht₁
  have hout : ∃ z ∈ Y, ∃ s, 0 < height p s z := by
    rcases hmode with hL | ⟨s, hs, _⟩
    · have hWo : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
      have hWc : Convex ℝ W := convex_halfSpace_gt Complex.reLm.isLinear R
      obtain ⟨ψ, hψ, hψ₁, hψroot⟩ := exists_analytic_branch_of_convex P hP W hWo hWc
        (fun t ht => hsimple t (hWV ht)) e₁.val e₁.property he₁W
      let root (t : ℂ) : E := if ht : t ∈ W then ⟨(t, ψ t), hψroot t ht⟩ else e₁
      have hroot (t : ℂ) (ht : t ∈ W) : (root t).val = (t, ψ t) := by simp [root, ht]
      have hroot₁ : root (π e₁) = e₁ := by
        apply Subtype.ext
        rw [hroot _ he₁W]
        change (e₁.val.1, ψ e₁.val.1) = e₁.val
        rw [hψ₁]
      have hroot_cont : ContinuousOn root W := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        have he : W.domRestrict root = fun t : W => (⟨(t.val, ψ t.val), hψroot t.val t.property⟩ : E) := by
          funext t
          exact dif_pos t.property
        rw [he]
        exact (continuous_subtype_val.prodMk
          (continuousOn_iff_continuous_domRestrict.mp hψ.continuousOn)).subtype_mk _
      have hrootT : MapsTo root W T := by
        intro t ht
        change (root t).val.1 ∈ V
        rw [hroot t ht]
        exact hWV ht
      have hrootB (t : ℂ) (ht : t ∈ W) : root t ∈ B := by
        have hjoin := ((hWc.isPathConnected ⟨t, ht⟩).joinedIn (π e₁) he₁W t ht).map_continuousOn hroot_cont
        rw [hroot₁] at hjoin
        exact he₁B.trans (hjoin.mono (image_subset_iff.mpr hrootT))
      let shift (z : ℂ) := (R : ℂ) + z
      have hshift : MapsTo shift HalfPlanePick.right W := by
        intro z hz
        change R < ((R : ℂ) + z).re
        rw [Complex.add_re, Complex.ofReal_re]
        exact lt_add_of_pos_right _ hz
      let k (z : ℂ) : Params := fun i =>
        (specializePolynomial (N i) (shift z)).eval (ψ (shift z)) / d.eval (shift z)
      have hkD (i : Fin 6) : DifferentiableOn ℂ (fun z => k z i) HalfPlanePick.right := by
        have hdshift : Differentiable ℂ shift := by fun_prop
        have hc : DifferentiableOn ℂ (fun z => (shift z, ψ (shift z))) HalfPlanePick.right :=
          hdshift.differentiableOn.prodMk (hψ.differentiableOn.comp hdshift.differentiableOn hshift)
        exact (((contDiff_eval_pair (N i)).differentiable (by simp)).differentiableOn.comp hc
          (mapsTo_univ _ _)).div (d.differentiable.comp hdshift).differentiableOn
          (fun z hz => (hgood (hWV (hshift hz))).1)
      have hkroot (z : ℂ) (hz : z ∈ HalfPlanePick.right) : k z = recover (root (shift z)) := by
        ext i
        dsimp [k, recover]
        rw [hroot _ (hshift hz)]
      have hkbase (z : ℂ) (hz : z ∈ HalfPlanePick.right) :
          aeval (k z) (excess U p) = (R : ℂ) + z := by
        rw [hkroot z hz, ← hL, (hrec _ (hrootT (hshift hz))).2]
        change (root (shift z)).val.1 = _
        rw [hroot _ (hshift hz)]
      obtain ⟨z, hz, s, hs⟩ := positive_height_on_sheet U p k R hkD hkbase
      exact ⟨k z, ⟨root (shift z), hrootB _ (hshift hz), (hkroot z hz).symm⟩, s, hs⟩
    · refine ⟨recover e₁, ⟨e₁, he₁B, rfl⟩, s, ?_⟩
      rw [height, ← hs, (hrec e₁ he₁B.target_mem).2, he₁]
      change 0 < ((R + 1 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      linarith
  obtain ⟨z, hz, s, hs⟩ := hout
  have hs' : s ∉ contacts p y := fun h => (ne_of_gt hs) (hYfix z hz s h)
  obtain ⟨z', _, hmax', hpos', hstrict⟩ := gain_on_preconnected_fiber U p y Y hY hyY
    (fun s => by
      by_cases hs : s ∈ contacts p x
      · exact (hfixed y hy s hs).le
      · exact (hyneg s hs).le)
    hYfix hYpos ⟨z, hz, s, hs', hs.le⟩
  exact ⟨z', hmax', hpos', by simpa only [hy_contact] using hstrict⟩

theorem grow_below_seven (U : unitary Mat) (p : Perm) (x : Params)
    (hmax : ∀ s, height p s x ≤ 0) (hpos : 0 < (aeval x (excess U p)).re)
    (hcard : (contacts p x).card < 7) :
    ∃ y, (∀ s, height p s y ≤ 0) ∧ 0 < (aeval y (excess U p)).re ∧
      contacts p x ⊂ contacts p y := by
  classical
  let S := (contacts p x).erase p
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let F (i : Fin S.card) : Poly := centered p (e.symm i).1
  have hp : p ∈ contacts p x := (mem_contacts p p x).mpr (by simp [height, centered])
  have hsize : S.card < 6 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hp]
    omega
  obtain ⟨P, hP, hPx⟩ := exists_minimal_prime_lt_point F x hsize
  have : P.IsPrime := hP.isPrime
  obtain ⟨Q, hQprime, hPQ, hQx, hQ, parameter, param_inj, param_fin⟩ := exists_curve_prime_lt_point P x hPx
  have hx : x ∈ zeroLocus ℂ Q := fun g hg => (mem_vanishingIdeal_singleton_iff x g).mp (hQx.le hg)
  have hfix (y : Params) (hy : y ∈ zeroLocus ℂ Q) (s : Perm) (hs : s ∈ contacts p x) :
      height p s y = 0 := by
    by_cases he : s = p
    · simp [he, height, centered]
    · let j : S := ⟨s, Finset.mem_erase.mpr ⟨he, hs⟩⟩
      have hj := (mem_zeroLocus_fiberIdeal F x y).mp
        (fun g hg => hy g (hPQ (hP.le hg))) (e j)
      have h' : aeval y (centered p s) = aeval x (centered p s) := by
        simpa [F, j] using hj
      exact (congrArg Complex.re h').trans ((mem_contacts p s x).mp hs)
  by_cases hL : ∃ t : ℂ, excess U p - C t ∈ Q
  · obtain ⟨t, ht⟩ := hL
    have hval (y : Params) (hy : y ∈ zeroLocus ℂ Q) : aeval y (excess U p) = t :=
      sub_eq_zero.mp (by simpa only [map_sub, aeval_C, Algebra.algebraMap_self_apply] using hy _ ht)
    obtain ⟨yc, hyc, hne⟩ := exists_distinct_point_of_prime_lt Q x hQx
    obtain ⟨hc, hfun⟩ := regular_of_failure U p x hmax hpos
    have hd : ∃ s, aeval x (centered p s) ≠ aeval yc (centered p s) := by
      by_contra! h
      exact hne (centered_separates x p hc hfun yc (fun s => (h s).symm))
    obtain ⟨s, hs⟩ := hd
    have hf (t : ℂ) (ht : centered p s - C t ∈ Q) : False := by
      have hv (y : Params) (hy : y ∈ zeroLocus ℂ Q) : aeval y (centered p s) = t :=
        sub_eq_zero.mp (by simpa only [map_sub, aeval_C, Algebra.algebraMap_self_apply] using hy _ ht)
      exact hs ((hv x hx).trans (hv yc hyc).symm)
    exact gain_on_curve hQ parameter param_inj param_fin U p x hx hmax hpos hfix (centered p s) hf
      (.inr ⟨s, rfl, fun y hy => (hval y hy).trans (hval x hx).symm⟩)
  · exact gain_on_curve hQ parameter param_inj param_fin U p x hx hmax hpos hfix (excess U p)
      (fun t ht => hL ⟨t, ht⟩) (.inl rfl)

end OMA.MDO4.CurveContactGrowth

namespace OMA.MDO4.SevenContactGrowthStep

open scoped BigOperators Matrix

open MvPolynomial ContactGrowth

open ProductCone (Perm)

open SpectralOrbit (Unitary4)

private theorem excess_value (U : Unitary4) (p : Perm) (x : Params) :
    (aeval x (excess U p)).re = (∑ s, weight U s * (aeval x (matching s)).re) -
      (aeval x (matching p)).re := by
  have hm : (∑ s, weight U s) = 1 :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  rw [eval_excess]
  simp only [centered, map_sub, Complex.sub_re, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul]

private theorem lifted_chart (x : Params) :
    ∃ (d : Fin 4 → ℂ) (g : (ℂ × ℂ) →ₗ[ℝ] ℝ), ∀ s : Perm,
      (aeval x (matching s)).re = g (DenseNodes.liftedVertex 0 1 2 d s) := by
  refine ⟨x ∘ nodeIndex, DenseNodes.coordinateFunctional ![(x 4).re,-(x 4).im,(x 5).re,-(x 5).im], ?_⟩
  intro s
  let P := x (nodeIndex (s 0)) * (1+x (nodeIndex (s 1)))
  let Q := P*x (nodeIndex (s 2))
  have h : aeval x (matching s) = x 4*P+x 5*Q := by
    rw [eval_matching]
    change P*(x 4+x 5*x (nodeIndex (s 2))) = _
    dsimp only [Q]
    ring
  change (aeval x (matching s)).re = DenseNodes.coordinateFunctional _ (P,Q)
  rw [h, DenseNodes.coordinate_apply]
  simp [Complex.add_re, Complex.mul_re]
  ring

theorem reach (U : Unitary4) (p : Perm) (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ)
    (hmax : ∀ s, f (DenseNodes.liftedVertex 0 1 2 c s) ≤ f (DenseNodes.liftedVertex 0 1 2 c p))
    (hstrict : f (DenseNodes.liftedVertex 0 1 2 c p) < ∑ s, weight U s * f (DenseNodes.liftedVertex 0 1 2 c s)) :
    ∃ (d : Fin 4 → ℂ) (g : (ℂ × ℂ) →ₗ[ℝ] ℝ),
      (∀ s, g (DenseNodes.liftedVertex 0 1 2 d s) ≤ g (DenseNodes.liftedVertex 0 1 2 d p)) ∧
      g (DenseNodes.liftedVertex 0 1 2 d p) < ∑ s, weight U s * g (DenseNodes.liftedVertex 0 1 2 d s) ∧
      7 ≤ (Finset.univ.filter fun s =>
        g (DenseNodes.liftedVertex 0 1 2 d s) = g (DenseNodes.liftedVertex 0 1 2 d p)).card := by
  classical
  obtain ⟨α, β, hf⟩ := SpectralContact.exists_coefficients f
  let x : Params := ![c 0, c 1, c 2, c 3, α, β]
  have hnodes : x ∘ nodeIndex = c := by funext i; fin_cases i <;> rfl
  have hx (s : Perm) : (aeval x (matching s)).re = f (DenseNodes.liftedVertex 0 1 2 c s) := by
    obtain ⟨i, rfl⟩ := BlockGapRelabel.permutationEquiv.surjective s
    rw [eval_matching, hnodes, show x 4 = α from rfl, show x 5 = β from rfl]
    exact (hf c i).symm
  let bad (z : Params) := (∀ s, height p s z ≤ 0) ∧ 0 < (aeval z (excess U p)).re
  have start : bad x := by
    constructor
    · simpa only [height, centered, map_sub, Complex.sub_re, hx, sub_nonpos] using hmax
    · simpa only [excess_value, hx, sub_pos] using hstrict
  obtain ⟨y, ⟨hy, he⟩, hcard⟩ := reach_seven (contacts p) bad
    (fun z hz hs => by
      obtain ⟨v, hv, hp, hnew⟩ := CurveContactGrowth.grow_below_seven U p z hz.1 hz.2 hs
      exact ⟨v, ⟨hv, hp⟩, hnew⟩) ⟨x, start⟩
  obtain ⟨d, g, hscore⟩ := lifted_chart y
  refine ⟨d, g, ?_, ?_, ?_⟩
  · simpa only [height, centered, map_sub, Complex.sub_re, hscore, sub_nonpos] using hy
  · simpa only [excess_value, hscore, sub_pos] using he
  · have hc : contacts p y = Finset.univ.filter (fun s =>
        g (DenseNodes.liftedVertex 0 1 2 d s) = g (DenseNodes.liftedVertex 0 1 2 d p)) := by
      ext s
      simp only [mem_contacts, height, centered, map_sub, Complex.sub_re, hscore, sub_eq_zero,
        Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [hc] using hcard

end OMA.MDO4.SevenContactGrowthStep


theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro U p w h c f hm hp
  exact OMA.MDO4.SevenContactGrowthStep.reach U p c f hm hp
