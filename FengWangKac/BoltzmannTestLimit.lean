import FengWangKac.BoltzmannGeneratorMeas
import FengWangKac.BoltzmannGeneratorBound
import FengWangKac.BoltzmannParticleLaw
import FengWangKac.BoltzmannCutoffWeak

/-! # Convergence of the time-dependent generator expectations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {D : ℝ}

def action (b : Angular) (γ : ℝ) (G F : Configuration n → ℝ) :=
  ∫ V, F V * generator b γ G V

theorem ParticleLaw.integrable_test (hw : ParticleLaw f C a F) (hn : 2 ≤ n)
    (hb : b.Folded) (hl : -3 ≤ γ) (hγ : γ ≤ 0) (ha : 0 < a) (hg : TestBound G D) :
    Integrable (fun V => F V * generator b γ G V) := by
  refine (generatorBound_integrable hl hγ ha C D b).mono'
    (hw.integrable.1.mul (measurable_generator hb hγ hg).aestronglyMeasurable) ?_
  exact test_bound_of_profile hw.bounds (generator_bound hn hb hγ hg)

namespace GaussianDatum

def approxAction (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (G : Configuration n → ℝ) (ε t : ℝ) :=
  ∫ V, hf.truncated hn hb hγ ε t V * master (cutoff b γ (radius ε).val) G V

theorem approx_continuous (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (hg : MemLp G 2) (ε : ℝ) :
    Continuous (hf.approxAction hn hb hγ G ε) :=
  master_continuous hn (cutoff_frequency hb hγ (radius ε).property.1
    (radius ε).property.2) (hf.initial n) hg

theorem approx_weak (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (hg : MemLp G 2) (ε t : ℝ) :
    (∫ V, G V * hf.truncated hn hb hγ ε t V) = (∫ V, G V * hf.initial n V) +
      ∫ s in (0:ℝ)..t, hf.approxAction hn hb hγ G ε s :=
  master_weak hn (cutoff_frequency hb hγ (radius ε).property.1
    (radius ε).property.2) (hf.initial n) hg t

theorem approx_bound (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hg : TestBound G D) (ε : ℝ) (ht : 0 ≤ t) :
    ‖hf.approxAction hn hb hγ G ε t‖ ≤
      ∫ V : Configuration n, profile C a V * generatorBound b γ D V := by
  apply norm_integral_le_of_norm_le (generatorBound_integrable hl hγ hf.decay C D b)
  exact test_bound_of_profile (hf.truncated_law hn hb hγ ε ht).bounds
    (master_bound hn hb hγ hg (radius ε).property.1 (radius ε).property.2)

theorem action_limit (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hg : TestBound G D) (ht : 0 ≤ t) :
    Tendsto (fun ε => hf.approxAction hn hb hγ G ε t)
      (𝓝[>] (0:ℝ)) (𝓝 (action b γ G (hf.solution hn hb hγ t))) := by
  refine dominated_test (strong_limit hn hb hγ ht (hf.initial n))
    (G := fun ε => master (cutoff b γ (radius ε).val) G) (g := generator b γ G)
    (generatorBound_integrable hl hγ hf.decay C D b)
    (Eventually.of_forall fun _ =>
      (measurable_master _ hg.smooth.continuous.measurable).aestronglyMeasurable) ?_ ?_
  · exact Eventually.of_forall fun ε =>
      test_bound_of_profile (hf.truncated_law hn hb hγ ε ht).bounds
        (master_bound hn hb hγ hg (radius ε).property.1 (radius ε).property.2)
  filter_upwards with V
  refine (generator_limit hb hγ hg V).congr' ?_
  filter_upwards [eventually_radius] with ε he
  rw [radius,dif_pos he]

end GaussianDatum
end FengWangKac.Boltzmann
