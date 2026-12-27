import FengWangKac.BoltzmannGaussian
import FengWangKac.BoltzmannSymmetry

/-! # The initial tensor from a one-particle bound almost everywhere -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}

structure GaussianDatum (f : Velocity → ℝ) (C a : ℝ) : Prop where
  amplitude : 0 < C
  decay : 0 < a
  integrable : Integrable f
  mass : (∫ v, f v) = 1
  bounds : ∀ᵐ v ∂volume, f v ∈ Icc 0 (bell C a v)

namespace GaussianDatum

theorem tensor_bounds (hf : GaussianDatum f C a) (n : ℕ) :
    ∀ᵐ V : Configuration n ∂volume, tensorDensity f V ∈ Icc 0 (profile C a V) := by
  have he : ∀ᵐ V : Configuration n ∂volume, ∀ i, f (V i) ∈ Icc 0 (bell C a (V i)) :=
    Filter.eventually_all.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure Velocity))
        (i := i)).eventually hf.bounds
  filter_upwards [he] with V hv
  exact ⟨Finset.prod_nonneg (fun i _ => (hv i).1),
    Finset.prod_le_prod (fun i _ => (hv i).1) (fun i _ => (hv i).2)⟩

theorem tensor_L2 (hf : GaussianDatum f C a) (n : ℕ) :
    MemLp (tensorDensity (N := n) f) 2 := by
  apply (profile_L2 C hf.decay).mono' (tensorDensity_integrable hf.integrable).1
  filter_upwards [hf.tensor_bounds n] with V hv
  exact (Real.norm_of_nonneg hv.1).trans_le hv.2

def initial (hf : GaussianDatum f C a) (n : ℕ) : State n :=
  (hf.tensor_L2 n).toLp (tensorDensity f)

theorem initial_ae (hf : GaussianDatum f C a) (n : ℕ) :
    ⇑(hf.initial n) =ᵐ[volume] tensorDensity f :=
  (hf.tensor_L2 n).coeFn_toLp

theorem initial_mem (hf : GaussianDatum f C a) (n : ℕ) :
    hf.initial n ∈ Icc 0 (upper n C hf.decay) := by
  constructor
  · apply (Lp.coeFn_nonneg _).mp
    filter_upwards [hf.tensor_bounds n,hf.initial_ae n] with V hv he
    exact hv.1.trans_eq he.symm
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hf.tensor_bounds n,hf.initial_ae n,upper_ae n C hf.decay] with V hv he hu
  exact he.trans_le (hv.2.trans_eq hu.symm)

theorem initial_mass (hf : GaussianDatum f C a) (n : ℕ) :
    (∫ V, hf.initial n V) = 1 :=
  (integral_congr_ae (hf.initial_ae n)).trans (tensorDensity_mass_one hf.mass)

theorem initial_exchangeable (hf : GaussianDatum f C a) (n : ℕ) :
    ExchangeableDensity (hf.initial n) := by
  intro ρ
  filter_upwards [hf.initial_ae n,(relabel_measurePreserving ρ).quasiMeasurePreserving.ae
    (hf.initial_ae n)] with V hv hr
  exact hr.trans ((tensorDensity_permute f V ρ).trans hv.symm)

end GaussianDatum
end FengWangKac.Boltzmann
