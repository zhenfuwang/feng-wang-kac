import FengWangKac.BoltzmannData
import FengWangKac.BoltzmannConservation

/-! # Particle laws at fixed time for nonpositive kinetic exponents -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}

structure ParticleLaw (f : Velocity → ℝ) (C a : ℝ) (F : Configuration n → ℝ) : Prop where
  integrable : Integrable F
  bounds : ∀ᵐ V ∂volume, F V ∈ Icc 0 (profile C a V)
  mass : (∫ V, F V) = 1
  symmetric : ExchangeableDensity F
  joint : momentumEnergyLaw F = momentumEnergyLaw (tensorDensity (N := n) f)

namespace GaussianDatum

theorem particle_law (hf : GaussianDatum f C a) (hm : x ∈ Icc 0 (upper n C hf.decay))
    (hs : ExchangeableDensity x) (hc : Conserves (hf.initial n) x) :
    ParticleLaw f C a x := by
  have he := upper_envelope n C hf.decay
  have hi := he.integrable_of_mem hm
  have hi₀ := he.integrable_of_mem (hf.initial_mem n)
  have hp := (hf.initial_mem n).1
  refine ⟨hi,?_,(hc.mass hi₀ hi hp hm.1).trans (hf.initial_mass n),hs,?_⟩
  · filter_upwards [(Lp.coeFn_nonneg _).mpr hm.1,(Lp.coeFn_le _ _).mpr hm.2,
      upper_ae n C hf.decay] with V hv hw he'
    exact ⟨hv,hw.trans_eq he'⟩
  rw [hc.law_eq hi₀ hi hp hm.1]
  unfold momentumEnergyLaw
  congr 1
  exact withDensity_congr_ae ((hf.initial_ae n).mono fun V hv => congrArg ENNReal.ofReal hv)

def truncated (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (ε t : ℝ) : State n :=
  (regularized hn hb hγ ε).flow t (hf.initial n)

def solution (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (t : ℝ) : State n :=
  evolution hn hb hγ t (hf.initial n)

theorem truncated_law (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (ε : ℝ) (ht : 0 ≤ t) : ParticleLaw f C a (hf.truncated hn hb hγ ε t) :=
  hf.particle_law ((upper_envelope n C hf.decay).cutoff_mem hn hb hγ ε ht (hf.initial_mem n))
    (cutoff_exchangeable hn hb hγ ε ht (hf.initial_exchangeable n))
    (cutoff_conserves hn hb hγ ε ht _)

theorem law (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (ht : 0 ≤ t) : ParticleLaw f C a (hf.solution hn hb hγ t) :=
  hf.particle_law ((upper_envelope n C hf.decay).evolution_mem hn hb hγ ht (hf.initial_mem n))
    (evolution_exchangeable hn hb hγ ht (hf.initial_exchangeable n))
    (evolution_conserves hn hb hγ ht _)

theorem solution_zero (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) : ⇑(hf.solution hn hb hγ 0) =ᵐ[volume] tensorDensity f := by
  rw [solution,evolution_zero]
  exact hf.initial_ae n

theorem solution_limit (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (ht : 0 ≤ t) :
    Tendsto (fun ε => ∫ V, |hf.truncated hn hb hγ ε t V - hf.solution hn hb hγ t V|)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
  (upper_envelope n C hf.decay).l1_limit hn hb hγ ht (hf.initial_mem n)

end GaussianDatum
end FengWangKac.Boltzmann
