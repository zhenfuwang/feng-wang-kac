import FengWangKac.EmpiricalBasic
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Continuous tensor tests determine weak convergence

On a compact subset of an open set, finitely many tensor products of
one-coordinate cutoffs suffice to cover the compact set. The complement
of the product of their complements takes values in [0,1] even where the
cutoffs overlap. Its integrals converge by a finite expansion into tensor
tests. Inner regularity then gives the open-set criterion of Portmanteau.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace FengWangKac

variable {k : ℕ} {μ : ℕ → ProbabilityMeasure (Configuration k)}
  {ν : ProbabilityMeasure (Configuration k)}

namespace TensorWeak

/-- Integrability is retained when forming differences of test functions. -/
private def Converges (μ : ℕ → ProbabilityMeasure (Configuration k))
    (ν : ProbabilityMeasure (Configuration k)) (g : Configuration k → ℝ) :=
  (∀ ρ : ProbabilityMeasure (Configuration k), Integrable g (ρ : Measure (Configuration k))) ∧
    Tendsto (fun n => ∫ V, g V ∂(μ n : Measure (Configuration k))) atTop
      (𝓝 (∫ V, g V ∂(ν : Measure (Configuration k))))

private theorem Converges.sub {g h : Configuration k → ℝ}
    (hg : Converges μ ν g) (hh : Converges μ ν h) :
    Converges μ ν (fun V => g V - h V) := by
  refine ⟨fun ρ => (hg.1 ρ).sub (hh.1 ρ), ?_⟩
  simp_rw [integral_sub (hg.1 _) (hh.1 _)]
  exact hg.2.sub hh.2

/-- Expanding one complement at a time only requires closure of the
one-coordinate tests under multiplication. -/
private theorem finite_union {ι : Type} (s : Finset ι)
    (ψ : ι → Fin k → Velocity → ℝ) (hc : ∀ a i, Continuous (ψ a i))
    (hb : ∀ a i v, |ψ a i v| ≤ 1)
    (h : ∀ φ : Fin k → Velocity → ℝ, (∀ i, Continuous (φ i)) →
      (∀ i v, |φ i v| ≤ 1) → Converges μ ν (tensorTest φ)) :
    Converges μ ν (fun V => 1 - ∏ a ∈ s, (1 - tensorTest (ψ a) V)) := by
  classical
  have hprod (t : Finset ι) (φ : Fin k → Velocity → ℝ) (hφ : ∀ i, Continuous (φ i))
      (hφb : ∀ i v, |φ i v| ≤ 1) :
      Converges μ ν (fun V => tensorTest φ V * ∏ a ∈ t, (1 - tensorTest (ψ a) V)) := by
    induction t using Finset.induction_on generalizing φ with
    | empty => simpa using h φ hφ hφb
    | @insert a t ha ih =>
      have h₁ := ih φ hφ hφb
      have h₂ := ih (fun i v => φ i v * ψ a i v) (fun i => (hφ i).mul (hc a i))
        (fun i v => by rw [abs_mul]; exact mul_le_one₀ (hφb i v) (abs_nonneg _) (hb a i v))
      convert h₁.sub h₂ using 1
      funext V
      rw [Finset.prod_insert ha, show tensorTest (fun i v => φ i v * ψ a i v) V =
        tensorTest φ V * tensorTest (ψ a) V by simp only [tensorTest, Finset.prod_mul_distrib]]
      ring
  have h₁ := h (fun _ _ => 1) (fun _ => continuous_const) (by simp)
  have h₂ := hprod s (fun _ _ => 1) (fun _ => continuous_const) (by simp)
  simpa only [tensorTest, Finset.prod_const_one, one_mul] using h₁.sub h₂

/-- A tensor cutoff that equals one on the ball of half the given radius. -/
private def factor (R : ℝ) (x v : Velocity) : ℝ :=
  max 0 (min 1 ((R - dist v x) / (R / 2)))

private theorem factor_mem (R : ℝ) (x v : Velocity) : factor R x v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem tensor_one {R : ℝ} (hR : 0 < R) {x V : Configuration k}
    (hv : V ∈ Metric.ball x (R/2)) :
    tensorTest (fun i => factor R (x i)) V = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have h := (dist_pi_lt_iff (half_pos hR)).mp (Metric.mem_ball.mp hv) i
  have he : 1 ≤ (R - dist (V i) (x i)) / (R / 2) :=
    (le_div_iff₀ (half_pos hR)).mpr (by linarith)
  simp only [factor,min_eq_left he,max_eq_right zero_le_one]

private theorem tensor_zero {R : ℝ} (hR : 0 < R) {x V : Configuration k}
    (hv : V ∉ Metric.ball x R) :
    tensorTest (fun i => factor R (x i)) V = 0 := by
  rw [Metric.mem_ball,dist_pi_lt_iff hR] at hv
  obtain ⟨i,hi⟩ := not_forall.mp hv
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hi)) (half_pos hR).le))

/-- A continuous minorant of an open set which equals one on the chosen
compact subset. Only convergence of tensor integrals is used. -/
private theorem sandwich (h : ∀ φ : Fin k → Velocity → ℝ, (∀ i, Continuous (φ i)) →
    (∀ i v, |φ i v| ≤ 1) → Converges μ ν (tensorTest φ))
    {K G : Set (Configuration k)} (hK : IsCompact K) (hG : IsOpen G) (hsub : K ⊆ G) :
    ∃ g : Configuration k → ℝ, Converges μ ν g ∧ K.indicator 1 ≤ g ∧ g ≤ G.indicator 1 := by
  classical
  choose R hR hball using fun x : K => Metric.isOpen_iff.mp hG x.val (hsub x.property)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.val (R x / 2))
    (fun _ => Metric.isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hR _))⟩)
  let ψ (x : K) (i : Fin k) := factor (R x) (x.val i)
  have hc (x : K) (i) : Continuous (ψ x i) := by unfold ψ factor; fun_prop
  have hb (x : K) (i) (v) : |ψ x i v| ≤ 1 := by
    have he : ψ x i v ∈ Icc (0:ℝ) 1 := factor_mem _ _ _
    exact (abs_of_nonneg he.1).trans_le he.2
  have hnn (x : K) (V) : 0 ≤ tensorTest (ψ x) V :=
    Finset.prod_nonneg fun _ _ => (factor_mem _ _ _).1
  have hle (x : K) (V) : tensorTest (ψ x) V ≤ 1 :=
    (le_abs_self _).trans (abs_tensorTest_le (hb x) V)
  refine ⟨_,finite_union s ψ hc hb h,?_,?_⟩
  · intro V
    by_cases hv : V ∈ K
    · obtain ⟨x,hx,hv'⟩ := mem_iUnion₂.mp (hs hv)
      have he : tensorTest (ψ x) V = 1 := tensor_one (hR x) hv'
      have hz : ∏ a ∈ s, (1 - tensorTest (ψ a) V) = 0 :=
        Finset.prod_eq_zero hx (sub_eq_zero.mpr he.symm)
      simp only [indicator_of_mem hv,Pi.one_apply,hz,sub_zero,le_refl]
    · rw [indicator_of_notMem hv]
      exact sub_nonneg.mpr (Finset.prod_le_one (fun x _ => sub_nonneg.mpr (hle x V))
        fun x _ => sub_le_self _ (hnn x V))
  · intro V
    by_cases hv : V ∈ G
    · rw [indicator_of_mem hv, Pi.one_apply]
      exact sub_le_self _ (Finset.prod_nonneg fun x _ => sub_nonneg.mpr (hle x V))
    · have he (x : K) : tensorTest (ψ x) V = 0 :=
        tensor_zero (hR x) (fun hV => hv (hball x hV))
      simp only [indicator_of_notMem hv,he,sub_zero,Finset.prod_const_one,sub_self,le_refl]

private theorem indicator_integral (ρ : ProbabilityMeasure (Configuration k))
    {S : Set (Configuration k)} (hs : MeasurableSet S) :
    (∫ V, S.indicator (1 : Configuration k → ℝ) V ∂(ρ : Measure (Configuration k))) = ρ S := by
  rw [integral_indicator_one hs]
  rfl

private theorem weak_limit (h : ∀ φ : Fin k → Velocity → ℝ, (∀ i, Continuous (φ i)) →
    (∀ i v, |φ i v| ≤ 1) → Converges μ ν (tensorTest φ)) : Tendsto μ atTop (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp))
    (by isBoundedDefault)).2 fun r hr => ?_
  have hr' : (r : ℝ≥0∞) < (ν : Measure (Configuration k)) G := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.coe_lt_coe.mpr hr
  obtain ⟨K,hKG,hK,hrK⟩ := hG.exists_lt_isCompact hr'
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hrK
  obtain ⟨g,hg,h₁,h₂⟩ := sandwich h hK hG hKG
  have hm := hK.isClosed.measurableSet
  have hlt : (r : ℝ) < ∫ V, g V ∂(ν : Measure (Configuration k)) := by
    refine lt_of_lt_of_le (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hrK)) ?_
    rw [← indicator_integral ν hm]
    exact integral_mono ((integrable_const (1:ℝ)).indicator hm) (hg.1 ν) h₁
  filter_upwards [hg.2.eventually (lt_mem_nhds hlt)] with n hn
  refine NNReal.coe_lt_coe.mp (lt_of_lt_of_le hn ?_)
  rw [← indicator_integral (μ n) hG.measurableSet]
  exact integral_mono (hg.1 _) ((integrable_const (1:ℝ)).indicator hG.measurableSet) h₂

end TensorWeak

/-- Weak convergence of probability laws on a fixed finite configuration
space is equivalent to convergence on continuous tensor tests whose
one-particle factors are bounded by one. -/
theorem tendsto_probabilityMeasure_iff_tensorTest :
    Tendsto μ atTop (𝓝 ν) ↔
      ∀ φ : Fin k → Velocity → ℝ, (∀ i, Continuous (φ i)) → (∀ i v, |φ i v| ≤ 1) →
        Tendsto (fun n => ∫ V, tensorTest φ V ∂(μ n : Measure (Configuration k))) atTop
          (𝓝 (∫ V, tensorTest φ V ∂(ν : Measure (Configuration k)))) := by
  constructor
  · intro h φ hc hb
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
      (BoundedContinuousFunction.ofNormedAddCommGroup (tensorTest φ)
        (continuous_tensorTest hc) 1 (fun V => by simpa using abs_tensorTest_le hb V))
  · intro h
    apply TensorWeak.weak_limit
    intro φ hc hb
    refine ⟨fun ρ => ?_, h φ hc hb⟩
    exact (integrable_const (1:ℝ)).mono' (continuous_tensorTest hc).aestronglyMeasurable
      (ae_of_all _ fun V => by simpa using abs_tensorTest_le hb V)

end FengWangKac
