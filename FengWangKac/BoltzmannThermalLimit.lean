import FengWangKac.BoltzmannPortionMoment
import FengWangKac.ParticleRatesCongr

/-! # Convergence of conditional entropy relative to a fixed Gaussian reference -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

theorem bell_mono (hC : 0 ≤ C) (hM : C ≤ M) (ha : B ≤ a) (v : Velocity) :
    bell C a v ≤ bell M B v :=
  mul_le_mul hM (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg _)))
    (exp_pos _).le (hC.trans hM)

theorem ParticleLaw.entropy_reference (hF : ParticleLaw f C a F) (hC : 0 < C) (ha : 0 < a)
    (hg : PositiveDensity g) (h : TwoGaussians g c M B A) :
    EntropyPair F (tensorDensity g) := by
  have hu : TwoGaussians g c (max C M) (min a B) A :=
    ⟨h.lower_pos,hC.trans_le (le_max_left _ _),lt_min ha h.decay,h.exponent,h.lower,
      fun v => (h.upper v).trans
        (bell_mono h.upper_pos.le (le_max_right _ _) (min_le_right _ _) v)⟩
  have hx : ParticleLaw f (max C M) (min a B) F := by
    refine ⟨hF.integrable,?_,hF.mass,hF.symmetric,hF.joint⟩
    filter_upwards [hF.bounds] with V hv
    refine ⟨hv.1,hv.2.trans ?_⟩
    unfold profile tensorDensity
    exact Finset.prod_le_prod (fun i _ => mul_nonneg hC.le (exp_pos _).le)
      (fun i _ => bell_mono hC.le (le_max_left _ _) (min_le_left _ _) (V i))
  exact hx.entropy_pair hg hu

namespace LogSlice

theorem reference_limit (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (ht : 0 ≤ t) (hg : PositiveDensity g)
    (h : TwoGaussians g d₀ M B D) :
    Tendsto (fun m : ℕ => retained (lowEnergy m n) (tensorDensity f) *
      normalizedEntropy ((particleForm hn hw).flow t (hf.datum.portion m n)) (tensorDensity g))
      atTop (𝓝 (normalizedEntropy (hf.datum.boundedFlow hn hw t) (tensorDensity g))) :=
  hf.datum.portion_entropy hf.density hf.bounds hn hw ht hg h
    ((hf.datum.bounded_law hn hw ht).entropy_reference hf.bounds.upper_pos hf.bounds.decay hg h)

theorem conditional_origin (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W.pair.Bounded K) :
    Tendsto (fun m : ℕ => retained (lowEnergy m n) (tensorDensity f) *
      normalizedEntropy (hf.datum.portion m n) (tensorDensity f)) atTop (𝓝 0) := by
  simpa only [GaussianDatum.boundedFlow, Form.flow_zero,
    normalizedEntropy_congr_left (hf.datum.initial_ae n),normalizedEntropy_self] using
      hf.reference_limit hn hw le_rfl hf.density hf.bounds

def thermalDrop (F G : Configuration n → ℝ) :=
  normalizedEntropy F (tensorDensity baseThermal) - normalizedEntropy G (tensorDensity baseThermal)

theorem drop_limit (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => retained (lowEnergy m n) (tensorDensity f) *
      ∫ r in (0:ℝ)..t, entropyLoss W ((particleForm hn hw).flow r (hf.datum.portion m n)))
      atTop (𝓝 (thermalDrop (hf.datum.initial n) (hf.datum.boundedFlow hn hw t))) := by
  have h₀ := hf.reference_limit hn hw le_rfl baseThermal_density baseThermal_bounds
  have h₁ := hf.reference_limit hn hw ht baseThermal_density baseThermal_bounds
  simp only [GaussianDatum.boundedFlow,Form.flow_zero] at h₀
  refine (h₀.sub h₁).congr' ?_
  filter_upwards [(hf.datum.retained_one hn).eventually (lt_mem_nhds zero_lt_one)] with m hm
  have hx := hf.datum.portion_law hf.density hf.bounds hm
  rw [← mul_sub,(hx.thermal_balance (lowEnergy_sector m n) hn hw ht).2.1]

end LogSlice

end FengWangKac.Boltzmann
