import FengWangKac.BoltzmannMatchingPattern
import FengWangKac.BoltzmannTransportCut

/-! # A cutoff-independent lower bound on the expected number of disjoint outgoing pairs -/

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
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

theorem GaussianDatum.expectation_limit (hf : GaussianDatum f C a)
    (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ht : 0 ≤ t)
    (hm : Measurable Φ) (hB : ∀ V, ‖Φ V‖ ≤ B) :
    Tendsto (fun ε => expectation (hf.truncated hn hb hγ ε t) Φ) (𝓝[>] (0:ℝ))
      (𝓝 (expectation (hf.solution hn hb hγ t) Φ)) := by
  have hi := (bounded_product (profile_integrable (n := n) C hf.decay) hm hB).norm
  refine dominated_test (G := fun _ => Φ) (strong_limit hn hb hγ ht (hf.initial n)) hi
    (Eventually.of_forall fun _ => hm.aestronglyMeasurable) ?_
    (ae_of_all _ fun _ => tendsto_const_nhds)
  filter_upwards with ε
  filter_upwards [(hf.truncated_law hn hb hγ ε ht).bounds] with V hv
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((Real.norm_of_nonneg hv.1).le.trans
    (hv.2.trans (le_abs_self _))) (norm_nonneg _)

namespace Matching.Pattern

variable (P : Pattern R)

def gain (f : Velocity → ℝ) (B C a L : ℝ) (b : Angular) (d D t : ℝ) :=
  P.largeGain f C a L b d D t * t - smallCost B C a L b*R^2*t*√t

theorem cutoff_gain (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hγ : VerySoft γ) (hb : b.Folded) (he : ∀ z, W z ≤ full b γ z)
    (hc : TestBound kernelPair B) (hl : (largePart W 1).pair.Bounded D)
    (hg : Creates (largePart W 1) P.marked P.first P.second P.edge R d₀)
    (ht : t ∈ Icc 0 1) (hm : (∫ v in P.marked, f v) ≤ t) :
    P.gain f B C a L b d₀ D t ≤ (n:ℝ)⁻¹ * expectation (hf.datum.boundedFlow hn hw t) P.test := by
  let W₁ := (smallDeflection 1).keep W
  have h₁ : W₁.pair.Bounded K := Rate.bounded_of_le hw ((smallDeflection 1).le W)
  have hu := split hf.datum hn hw h₁ hl ((smallDeflection 1).partition W) P.edgeMeas ht.1 R
  have hv := P.large_drift hf hn hw hγ hb he hl hg ht hm
  have hs := P.remote.small_drift P.edgeMeas P.symmetric P.markedMeas hc P.scale hf hn hw
    hγ hb he h₁ ((smallDeflection 1).le W) (smallDeflection_support W) ht hm
  have hp : 0 ≤ (n:ℝ)⁻¹ * expectation (tensorDensity f) (P.test (n := n)) :=
    mul_nonneg (by positivity) (integral_nonneg fun V =>
      mul_nonneg (tensorDensity_pos hf.density.pos V).le (P.test_nonneg V))
  unfold gain
  unfold drift at hv hu
  unfold test at hv hp ⊢
  linarith only [hu,hp,hv,(abs_le.mp hs).1]

theorem full_gain (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hc : TestBound kernelPair B)
    (hg : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Creates (largeCut b γ ε) P.marked P.first P.second P.edge R d₀)
    (ht : t ∈ Icc 0 1) (hm : (∫ v in P.marked, f v) ≤ t) :
    P.gain f B C a L b d₀ (largeFrequency b γ 1) t ≤
      (n:ℝ)⁻¹ * expectation (hf.datum.solution hn hb.folded hγ.nonpos t) P.test := by
  refine ge_of_tendsto ((hf.datum.expectation_limit hn hb.folded hγ.nonpos ht.1
    P.test_meas P.test_bound).const_mul _) ?_
  filter_upwards [hg,eventually_radius] with ε he hε
  have hr : (radius ε : ℝ) = ε := by simp [radius,hε]
  have hw := cutoff_frequency hb.folded hγ.nonpos (radius ε).property.1 (radius ε).property.2
  exact P.cutoff_gain hf hn hw hγ hb.folded (cutoff_le _ _ _) hc
    (largeCut_bounded hb hγ (radius ε)) (by rw [hr]; exact he) ht hm

end Matching.Pattern

end FengWangKac.Boltzmann
