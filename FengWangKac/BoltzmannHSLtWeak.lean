import FengWangKac.BoltzmannPairLimitLaw
import FengWangKac.BoltzmannHSLtApprox
import FengWangKac.BoltzmannHSLtEnvelope

/-! # Narrow pair convergence implies convergence for bounded measurable observables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


/-- Narrow convergence of the pair law at a single time. -/
def WeakPairConvergence (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∀ J M, Test J M → Continuous J → Tendsto (fun n => mean (Z n s) J) atTop
    (𝓝 (1/2 * ∫ p, product (u s) (u s) p * J p))

def WeakPairLimitAE (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), WeakPairConvergence Z u r

theorem PairConvergence.weak (h : PairConvergence Z u s) : WeakPairConvergence Z u s :=
  fun J M hJ _ => h J M hJ

open Comparison

theorem WeakPairConvergence.upgrade_entropy (h : WeakPairConvergence Z u s)
    (hu : Density (u s)) (hf : PositiveDensity f) (hK : 0 ≤ K)
    (hz : ∀ n, 2 ≤ n → ExchangeableDensity (Z n s) ∧
      EntropyPair (Z n s) (tensorDensity f) ∧ normalizedEntropy (Z n s) (tensorDensity f) ≤ K) :
    PairConvergence Z u s := by
  intro J M hJ
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let r := (8*K + 1)/ε
  have hr : 0 < r := by unfold r; positivity
  let d := min (ε/2) (ε / (2 * exp (r * (2*M))))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨J',hJ',hc,h₁,h₂⟩ := approximate hf hu hJ hd
  have ha : 4*K ≤ r * ε / 2 := by
    rw [show r * ε = 8*K+1 by unfold r; exact div_mul_cancel₀ _ hε.ne']
    linarith
  have hb : exp (r * (2*M)) * d ≤ ε/2 := by
    rw [mul_comm]
    have h' := (le_div_iff₀ (show 0 < 2 * exp (r * (2*M)) by positivity)).mp
      (show d ≤ ε / (2 * exp (r * (2*M))) from min_le_right _ _)
    linarith
  let T := fun J : Pair → ℝ => 1/2 * ∫ p, product (u s) (u s) p * J p
  have ht : dist (T J') (T J) ≤ ε/4 := by
    unfold T
    rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have hi : Integrable (product (u s) (u s)) := hu.integrable.mul_prod hu.integrable
    have hp : ∀ᵐ p ∂volume, 0 ≤ product (u s) (u s) p :=
      ae_of_all _ fun _ => mul_nonneg (hu.nonneg _) (hu.nonneg _)
    linarith only [(test_change hi hp hJ hJ').trans h₂,
      show d ≤ ε/2 from min_le_left _ _]
  filter_upwards [eventually_ge_atTop 2,(h J' M hJ' hc).eventually
    (Metric.ball_mem_nhds (T J') (show 0 < ε/4 by positivity))] with n hn he
  have hm : dist (mean (Z n s) J') (T J') < ε/4 := he
  have hx : dist (mean (Z n s) J) (mean (Z n s) J') ≤ ε/2 := by
    obtain ⟨hex,hF,hH⟩ := hz n hn
    rw [Real.dist_eq]
    apply (mul_le_mul_iff_right₀ (show 0 < 2*r by positivity)).mp
    refine (Comparison.pair_change hn hex hf hF hJ hJ' hr).trans ?_
    have hv := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ r * exp (r * (2*M)) by positivity)
    linarith only [ha,hH,hv,mul_le_mul_of_nonneg_left hb hr.le]
  have hy := dist_triangle (mean (Z n s) J) (mean (Z n s) J') (T J)
  have hw := dist_triangle (mean (Z n s) J') (T J') (T J)
  change dist (mean (Z n s) J) (T J) < ε
  linarith only [hx,hm,ht,hy,hw]

theorem WeakPairConvergence.upgrade (h : WeakPairConvergence Z u s) (hu : Density (u s))
    (hC : 0 < C) (ha : 0 < a) (hz : ∀ n, 2 ≤ n → ParticleLaw f C a (Z n s)) :
    PairConvergence Z u s := by
  apply h.upgrade_entropy hu (thermal_density (by positivity : 0 < 1/(2*a)) 0)
    (abs_nonneg (log (C / thermalScale (1/(2*a)))))
  exact fun n hn => ⟨(hz n hn).symmetric,profile_bound hC ha (hz n hn) hn⟩

theorem WeakPairLimitAE.upgrade (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hu : ∀ t, 0 ≤ t → Density (u t))
    (h : WeakPairLimitAE (particles hf hb hγ) u) : PairLimitAE (particles hf hb hγ) u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,h] with s hs hx
  have ht := (mem_Ioi.mp hs).le
  exact hx.upgrade (hu s ht) hf.bounds.upper_pos hf.bounds.decay
    (fun n hn => LongTime.law hf hb hγ hn ht)

end Continuation.PairLimit
end FengWangKac.Boltzmann
