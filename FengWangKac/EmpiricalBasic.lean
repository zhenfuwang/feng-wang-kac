import FengWangKac.SuperadditivityMarginals

/-!
# Empirical averages and tensor tests in Section 1.2

The number of particles indexes the configuration space. A marginal
observable is extended by zero for the finitely many particle counts
below its order. We use bounded continuous tests of norm at most one.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology

namespace FengWangKac

variable {N k : ℕ}

/-- Product of one bounded test per particle label. -/
def tensorTest (φ : Fin k → Velocity → ℝ) (V : Configuration k) := ∏ i, φ i (V i)

def marginalObservable (F : ∀ n, Configuration n → ℝ) {k : ℕ}
    (φ : Configuration k → ℝ) (N : ℕ) : ℝ :=
  if h : k ≤ N then ∫ V, φ V * marginalDensity h (F N) V else 0

/-- All fixed orders of normalized continuous tensor tests converge. -/
def TensorChaos (F : ∀ n, Configuration n → ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ φ : Fin k → Velocity → ℝ, (∀ i, Continuous (φ i)) →
    (∀ i v, |φ i v| ≤ 1) →
    Tendsto (marginalObservable F (tensorTest φ)) atTop (𝓝 (∫ V, tensorTest φ V * tensorDensity f V))

def empiricalAverage (φ : Velocity → ℝ) (V : Configuration N) := (∑ i, φ (V i)) / N

/-- Convergence in probability of the integral of each test against the empirical law. -/
def EmpiricalConvergence (F : ∀ n, Configuration n → ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ φ : Velocity → ℝ, Continuous φ → (∀ v, |φ v| ≤ 1) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => ∫ V in {V : Configuration n | ε ≤ |empiricalAverage φ V - ∫ v, φ v * f v|},
      F n V) atTop (𝓝 0)

theorem continuous_tensorTest {φ : Fin k → Velocity → ℝ} (hc : ∀ i, Continuous (φ i)) :
    Continuous (tensorTest φ) :=
  continuous_finset_prod _ fun i _ => (hc i).comp (continuous_apply i)

theorem abs_tensorTest_le {φ : Fin k → Velocity → ℝ} (hb : ∀ i v, |φ i v| ≤ 1)
    (V : Configuration k) : |tensorTest φ V| ≤ 1 := by
  rw [tensorTest,Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => hb i _

theorem integral_tensorTest (φ : Fin k → Velocity → ℝ) (f : Velocity → ℝ) :
    (∫ V, tensorTest φ V * tensorDensity f V) = ∏ i, ∫ v, φ i v * f v := by
  simp only [tensorTest,tensorDensity,← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => Velocity)
    (fun i v => φ i v * f v)

theorem continuous_empiricalAverage {φ : Velocity → ℝ} (hc : Continuous φ) :
    Continuous (empiricalAverage (N := N) φ) :=
  (continuous_finset_sum _ fun i _ => hc.comp (continuous_apply i)).div_const _

theorem abs_empiricalAverage_le {φ : Velocity → ℝ} (hb : ∀ v, |φ v| ≤ 1)
    (V : Configuration N) : |empiricalAverage φ V| ≤ 1 := by
  by_cases hn : N = 0
  · simp [empiricalAverage,hn]
  rw [empiricalAverage,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity : (0:ℝ) < N)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb (V i))

/-- Exchangeability suffices to identify all distinct ordered coordinate
tests. Finiteness of entropy plays no role in this identity. -/
theorem ExchangeableDensity.marginal_of_integrable {D : Configuration N → ℝ}
    (h : ExchangeableDensity D) (hi : Integrable D)
    (hk : k ≤ N) (ι : Fin k ↪ Fin N) :
    HasMarginalDensity D (marginalDensity hk D) ι := by
  let e : Fin k ⊕ Fin (N-k) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let j := Function.Embedding.inl.trans e.toEmbedding
  let d := j.toEquivRange.symm.trans ι.toEquivRange
  let σ := d.extendSubtype
  have hσ (i) : σ (j i) = ι i := by
    rw [show σ = d.extendSubtype from rfl,Equiv.extendSubtype_apply_of_mem d _ (Set.mem_range_self i)]
    change (ι.toEquivRange (j.toEquivRange.symm (j.toEquivRange i))).val = ι i
    rw [Equiv.symm_apply_apply]
    rfl
  have hp := volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl Velocity)
    (MeasurePreserving.id volume)
  intro φ hm hb
  calc
    _ = ∫ V, φ (V ∘ j) * D V := by
      refine Eq.trans ?_ (hp.integral_comp' _)
      apply integral_congr_ae
      filter_upwards [h σ] with V hv
      change φ (V ∘ ι) * D V = φ ((V ∘ σ) ∘ j) * D (V ∘ σ)
      rw [hv,show (V ∘ σ) ∘ j = V ∘ ι by funext i; simp only [Function.comp_apply,hσ]]
    _ = ∫ z : Configuration k × Configuration (N-k), φ z.1 * D (joinBlocks e z) := by
      refine ((measurePreserving_joinBlocks e).integral_comp' _).symm.trans ?_
      have he (z : Configuration k × Configuration (N-k)) : joinBlocks e z ∘ j = z.1 :=
        funext fun i => joinBlocks_apply e z (Sum.inl i)
      simp only [he]
    _ = _ := by
      have hJ := ((measurePreserving_joinBlocks e).integrable_comp_emb
        (joinBlocks e).measurableEmbedding).mpr hi
      have hT := hJ.bdd_mul (hm.comp measurable_fst).aestronglyMeasurable ⟨1,fun z => hb z.1⟩
      refine (integral_prod _ hT).trans ?_
      simp only [Function.comp_apply,integral_const_mul]
      rfl

namespace Empirical

variable {X : Type} [MeasureSpace X] {D : X → ℝ}

theorem abs_mean_le (hn : 0 ≤ᵐ[volume] D) (hm : (∫ x, D x) = 1)
    {φ : X → ℝ} (hb : ∀ x, |φ x| ≤ 1) : |∫ x, φ x * D x| ≤ 1 := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  refine abs_integral_le_integral_abs.trans ?_
  by_cases ht : Integrable (fun x => |φ x * D x|)
  · refine (integral_mono_ae ht hi ?_).trans_eq hm
    filter_upwards [hn] with x hx
    rw [abs_mul,abs_of_nonneg (show 0 ≤ D x from hx)]
    exact mul_le_of_le_one_left hx (hb x)
  · rw [integral_undef ht]
    exact zero_le_one

theorem abs_target_le {f φ : Velocity → ℝ} (hf : PositiveDensity f)
    (hb : ∀ v, |φ v| ≤ 1) : |∫ v, φ v * f v| ≤ 1 :=
  abs_mean_le (ae_of_all _ fun v => (hf.pos v).le) hf.mass hb

end Empirical
end FengWangKac
