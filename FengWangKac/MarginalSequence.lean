import FengWangKac.MarginalProbability
import FengWangKac.EmpiricalBasic

/-!
# Fixed-order marginal laws

To use a single sequence of probability measures we extend the marginal
by the limiting product for the finitely many indices below its order.
The choice has no effect on any convergence assertion.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology

namespace FengWangKac

variable {F : ∀ n, Configuration n → ℝ} {f : Velocity → ℝ} {k : ℕ}

def marginalSequence (F : ∀ n, Configuration n → ℝ) (f : Velocity → ℝ)
    (k n : ℕ) : Configuration k → ℝ :=
  if h : k ≤ n then marginalDensity h (F n) else tensorDensity f

def ProbabilityFamily (F : ∀ n, Configuration n → ℝ) : Prop :=
  ∀ n, 0 < n → (∀ᵐ V ∂volume, 0 ≤ F n V) ∧ (∫ V, F n V) = 1

theorem ProbabilityFamily.marginal (hF : ProbabilityFamily F) (hf : PositiveDensity f)
    (hk : 0 < k) (n : ℕ) :
    (∀ᵐ V ∂volume, 0 ≤ marginalSequence F f k n V) ∧ (∫ V, marginalSequence F f k n V) = 1 := by
  unfold marginalSequence
  split_ifs with h
  · obtain ⟨hn,hm⟩ := hF n (hk.trans_le h)
    let e : Fin k ⊕ Fin (n-k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
    have hp := measurePreserving_joinBlocks e
    have hi := (hp.integrable_comp_emb (joinBlocks e).measurableEmbedding).mpr
      (Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero))
    have ha : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, 0 ≤ F n (joinBlocks e (x,y)) :=
      Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hn)
    refine ⟨ha.mono fun _ hx => integral_nonneg_of_ae hx,?_⟩
    exact (integral_prod _ hi).symm.trans ((hp.integral_comp' _).trans hm)
  exact ⟨ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le,tensorDensity_mass_one hf.mass⟩

def ProbabilityFamily.marginalLaw (hF : ProbabilityFamily F) (hf : PositiveDensity f)
    (hk : 0 < k) (n : ℕ) : ProbabilityMeasure (Configuration k) :=
  probabilityOfDensity (hF.marginal hf hk n).1 (hF.marginal hf hk n).2

def PositiveDensity.productLaw (hf : PositiveDensity f) (k : ℕ) :
    ProbabilityMeasure (Configuration k) :=
  probabilityOfDensity (F := tensorDensity f) (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le)
    (tensorDensity_mass_one hf.mass)

def WeakChaos (hF : ProbabilityFamily F) (hf : PositiveDensity f) : Prop :=
  ∀ k : ℕ, ∀ hk : 0 < k, Tendsto (hF.marginalLaw hf hk) atTop (𝓝 (hf.productLaw k))

theorem ProbabilityFamily.observable (hF : ProbabilityFamily F) (hf : PositiveDensity f)
    (hk : 0 < k) (φ : Configuration k → ℝ) :
    (fun n => ∫ V, φ V ∂(hF.marginalLaw hf hk n : Measure (Configuration k))) =ᶠ[atTop]
      marginalObservable F φ := by
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨hp,hm⟩ := hF.marginal hf hk n
  change (∫ V, φ V ∂ParticleFisher.law (marginalSequence F f k n)) = _
  rw [ParticleFisher.integral_law (Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)) hp,
    marginalObservable,marginalSequence,dif_pos hn,dif_pos hn]

theorem PositiveDensity.integral_productLaw (hf : PositiveDensity f)
    (φ : Configuration k → ℝ) :
    (∫ V, φ V ∂(hf.productLaw k : Measure (Configuration k))) = ∫ V, φ V * tensorDensity f V :=
  ParticleFisher.integral_law (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le) _

end FengWangKac
