import FengWangKac.BoltzmannSectorEvolution
import FengWangKac.BoltzmannLocalization
import FengWangKac.BoltzmannLogSolution

/-! # Exact restriction of the bounded-frequency flow to the initial energy sector -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

theorem restrict_particle_op (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (K : ℝ) (x y : State n) :
    ⟪-((particleForm hn hw).op (restrictEnergy K x)),y⟫_ℝ =
      ∫ V, x V * master W ((lowEnergy K n).indicator y) V := by
  have he := particle_test hn hw (restrictEnergy K x) (Lp.memLp y)
  rw [Lp.toLp_coeFn] at he
  rw [inner_neg_left,he,neg_neg,master_restrict]
  apply integral_congr_ae
  filter_upwards [restrictEnergy_ae K x] with V hv
  rw [hv]
  by_cases hV : V ∈ lowEnergy K n <;> simp [hV]

theorem restrict_particle_flow (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (K : ℝ) (ht : 0 ≤ t) (x : State n) :
    restrictEnergy K ((particleForm hn hw).flow t x) =
      (particleForm hn hw).flow t (restrictEnergy K x) := by
  let X := fun r => (particleForm hn hw).flow r x
  have hm (r : ℝ) (hr : 0 ≤ r) : ‖restrictEnergy K (X r)‖ ≤ ‖x‖ :=
    (restrict_norm K _).trans ((particleForm hn hw).contraction hr x)
  have hu : WeakLinear (-(particleForm hn hw).op) (fun r => restrictEnergy K (X r)) := by
    intro y r _
    rw [ContinuousLinearMap.neg_apply,restrict_particle_op]
    simp only [restrict_pairing]
    have hg := (Lp.memLp y).indicator (lowEnergy_sector K n).measurable
    exact (master_derivative hn hw x hg r).hasDerivWithinAt
  simpa only [X,Form.flow_zero] using hu.eq_flow hm ht

theorem GaussianDatum.bounded_low (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded L) (ht : 0 ≤ t) :
    let K := tailLevel C a
    let S := lowEnergy K n
    let p := retained S (tensorDensity f)
    let y := (particleForm hn hw).flow t (hf.low n)
    S.indicator (hf.boundedFlow hn hw t) =ᵐ[volume] fun V => p * y V := by
  intro K S p y
  have he : y = p⁻¹ • restrictEnergy K (hf.boundedFlow hn hw t) := by
    unfold y GaussianDatum.low GaussianDatum.portion GaussianDatum.boundedFlow
    rw [map_smul,restrict_particle_flow hn hw K ht]
  have hp : 0 < p := hf.retained_pos hn
  rw [he]
  filter_upwards [Lp.coeFn_smul p⁻¹ (restrictEnergy K (hf.boundedFlow hn hw t)),
    restrictEnergy_ae K (hf.boundedFlow hn hw t)] with V hv hh
  rw [hv,Pi.smul_apply,smul_eq_mul,hh,mul_inv_cancel_left₀ hp.ne']

theorem GaussianDatum.bounded_comparison (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded L) (ht : 0 ≤ t) {g : Velocity → ℝ} (hg : PositiveDensity g)
    (h : TwoGaussians g c C a A) :
    let X := hf.boundedFlow hn hw t
    let Y := (particleForm hn hw).flow t (hf.low n)
    EntropyPair Y (tensorDensity g) →
      EntropyPair X (tensorDensity g) ∧ normalizedEntropy X (tensorDensity g) ≤
        normalizedEntropy Y (tensorDensity g) + tailError c C a A * exp (-2 * (n:ℝ)) := by
  intro X Y hy
  have hx := hf.bounded_law hn hw ht
  exact ⟨hx.entropy_pair hg h,hx.sector_comparison hg h hy hn (hf.retained_pos hn)
    (hf.retained_bound n).2 (hf.bounded_low hn hw ht)⟩

end FengWangKac.Boltzmann
