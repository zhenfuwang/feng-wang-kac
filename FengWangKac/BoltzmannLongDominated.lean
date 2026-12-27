import FengWangKac.BoltzmannLongCutoff

/-! # Continuity of entropy relative to a fixed Gaussian comparison density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}

theorem density_tendsto {P : ℕ → Configuration n → ℝ}
    (hp : Tendsto (fun j => P j V) atTop (𝓝 (F V))) (hg : 0 < G V) :
    Tendsto (fun j => entropyDensity (P j) G V) atTop (𝓝 (entropyDensity F G V)) := by
  have hh := ((ell_limit hp tendsto_const_nhds hg).sub
    (tendsto_const_nhds (x := G V))).add hp
  simpa only [ell,add_sub_cancel_right,sub_add_cancel,entropyDensity] using hh

theorem wider (hg : TwoGaussians g d M l D) (hc : 0 < C) (ha : 0 < a) :
    TwoGaussians g d (max C M) (min a l) D :=
    ⟨hg.lower_pos,hc.trans_le (le_max_left _ _),lt_min ha hg.decay,hg.exponent,hg.lower,
      fun v => (hg.upper v).trans
        (bell_mono hg.upper_pos.le (le_max_right _ _) (min_le_right _ _) v)⟩

theorem envelope_bound (hg : TwoGaussians g d M l D) (hc : 0 < C) (ha : 0 < a)
    (hF : ParticleLaw f C a F) :
    ∀ᵐ V ∂volume, ‖entropyDensity F (tensorDensity g) V‖ ≤
      entropyEnvelope d (max C M) (min a l) D V := by
  have hu := wider hg hc ha
  filter_upwards [hF.bounds] with V hv
  refine hu.envelope ⟨hv.1,hv.2.trans ?_⟩
  unfold profile tensorDensity
  exact Finset.prod_le_prod (fun i _ => mul_nonneg hc.le (exp_pos _).le)
    (fun i _ => bell_mono hc.le (le_max_left _ _) (min_le_left _ _) (V i))

theorem entropy_tendsto {P : ℕ → Configuration n → ℝ}
    (hg : Stationary g d M l D) (hc : 0 < C) (ha : 0 < a)
    (hF : ∀ j, ParticleLaw f C a (P j))
    (hp : ∀ᵐ V ∂volume, Tendsto (fun j => P j V) atTop (𝓝 (F V))) :
    Tendsto (fun j => normalizedEntropy (P j) (tensorDensity g))
      atTop (𝓝 (normalizedEntropy F (tensorDensity g))) := by
  have hu := wider hg.bounds hc ha
  refine Tendsto.const_mul (n:ℝ)⁻¹ (tendsto_integral_of_dominated_convergence
    (entropyEnvelope d (max C M) (min a l) D)
    (fun j => ((hF j).entropy_reference hc ha hg.density hg.bounds).integrable.aestronglyMeasurable)
    hu.envelope_integrable (fun j => envelope_bound hg.bounds hc ha (hF j)) ?_)
  exact hp.mono fun V hv => density_tendsto hv (tensorDensity_pos hg.density.pos V)

end LongTime

end FengWangKac.Boltzmann
