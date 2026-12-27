import FengWangKac.BoltzmannAdditiveSquare
import FengWangKac.BoltzmannBandWeight

/-! # Localized entropy control of high-energy pair fluctuations -/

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

def envelopeCost (A : ℝ) := (1+quadraticConstant)/(pairScale (8*A)/2)

theorem envelopeCost_pos (ha : 0 ≤ A) : 0 < envelopeCost A :=
  div_pos (by unfold quadraticConstant; positivity) (half_pos (pairScale_pos (by positivity)))

theorem envelope_statistic (hn : 2 ≤ n) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f)) (hc : Centered (hf.law : Measure Velocity) J)
    (hr : 0 < r) (ha : 0 ≤ A) (hS : MeasurableSet S)
    (hp : 3/4 ≤ (law (hf.law : Measure Velocity) n).real S)
    (he : Expected (hf.law : Measure Velocity) P A)
    (hj : ∀ p, (r⁻¹ * J p)^2 ≤ P p.1 + P p.2)
    (hw : ∀ V ∈ S, ∑ i, P (V i) ≤ A*n) :
    Expected (ParticleFisher.law F) (S.indicator (fun V => |perParticle J V|))
      (envelopeCost A * r * entropyScale F f) := by
  have hn' : 0 < n := by omega
  have hpos : 0 < (n:ℝ) := by positivity
  let s := pairScale (8*A) / 2
  have hs : 0 < s := half_pos (pairScale_pos (by positivity))
  have hu := scaled_center hc r⁻¹
  have hb := envelope_pair he hu.measurable hj
  have hd : 2*A ≤ 8*A := by linarith
  have hq := localized_quadratic hu hn le_rfl hS hp hb.integrable (hb.le.trans hd)
    (fun V hv => (envelope_rows he hu.measurable hj (hw V hv)).trans
      (mul_le_mul_of_nonneg_right hd hpos.le))
    (fun V hv Ξ hΞ => envelope_pool hj (hw V hv) (hw Ξ hΞ))
  have ht (V : Configuration n) :
      s/r * (n * |perParticle J V|) = s * |stat n (fun p => r⁻¹ * J p) V| := by
    rw [perParticle,abs_mul,abs_of_pos (inv_pos.mpr hpos),mul_inv_cancel_left₀ hpos.ne',
      ← scaled_stat hr,← mul_assoc,div_mul_cancel₀ _ hr.ne']
  rw [show envelopeCost A * r = (1+quadraticConstant)/(s/r) by
    change (1+quadraticConstant)/s*r = _
    rw [div_div_eq_mul_div _ s r,div_mul_eq_mul_div]]
  refine normalized_gibbs hn' hf hF (div_pos hs hr) hS (perParticle_abs_meas hc.measurable)
    (fun _ => abs_nonneg _) (by unfold quadraticConstant; positivity) ?_
  simp_rw [ht]
  exact ⟨hq.1,hq.2⟩

theorem BandBounds.statistic (h : BandBounds W f m δ s B) (hw : W.pair.Bounded K)
    (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*bandTail δ m^8) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F)
      ((highGood m (bandQuota δ B m)).indicator (fun V => |perParticle (centered W f) V|))
      (envelopeCost (bandVariance δ B) * bandTail δ m * entropyScale F f) := by
  have hn' : 0 < n := by omega
  have hc := centered_law (pairIntegrable_of_bounded hw h.density.integrable) h.density h.measurable
  exact envelope_statistic hn h.density hF hc (bandTail_pos _ _)
    (bandVariance_nonneg h.decay h.pos.le) (highGood_measurable _ _)
    (h.good_prob hn' he) h.mean_weight h.weight (fun _ hv => h.sample_weight hn' hv)

end FengWangKac.Boltzmann
