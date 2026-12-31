import FengWangKac.BoltzmannHSLtWeak
import FengWangKac.WeakEmpirical
import FengWangKac.EmpiricalMeasure

/-! # Classical weak chaos and bounded measurable pair tests -/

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
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


/-- The fixed-time particle density family, including the initialized one-particle law. -/
def family (Z : ∀ n, ℝ → State n) (s : ℝ) (n : ℕ) : Configuration n → ℝ := Z n s

theorem family_law (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : 0 ≤ s) :
    ProbabilityFamily (family (particles hf hb hγ) s) ∧
    ∀ n, 0 < n → ExchangeableDensity (family (particles hf hb hγ) s n) := by
  let F := family (particles hf hb hγ) s
  have hx (n : ℕ) : ((∀ᵐ V ∂volume, 0 ≤ F n V) ∧ (∫ V, F n V) = 1) ∧
      ExchangeableDensity (F n) := by
    by_cases hn : 2 ≤ n
    · have h := LongTime.law hf hb hγ hn hs
      exact ⟨⟨h.bounds.mono fun _ hv => hv.1,h.mass⟩,h.symmetric⟩
    unfold F family particles
    rw [dif_neg hn]
    exact ⟨⟨(hf.datum.initial_ae n).mono fun V hv =>
      (tensorDensity_pos hf.density.pos V).le.trans hv.ge,hf.datum.initial_mass _⟩,
      hf.datum.initial_exchangeable _⟩
  exact ⟨fun n _ => (hx n).1,fun n _ => (hx n).2⟩

theorem marginal_read (hz : ∀ n, 2 ≤ n → ParticleLaw f C a (Z n s))
    (hC : 0 < C) (ha : 0 < a) (hJ : Test J₁ M) :
    (fun n => mean (Z n s) J₁) =ᶠ[atTop] fun n =>
      1/2 * marginalObservable (family Z s) (Comparison.read J₁) n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hF := (Comparison.profile_bound hC ha (hz n hn) hn).1
  rw [Comparison.marginal_mean hn (hz n hn).symmetric
    (thermal_density (by positivity : 0 < 1/(2*a)) 0) hF hJ,
    marginalObservable,dif_pos hn]
  simp only [family,mul_comm (Comparison.read J₁ _)]

theorem weak_marginal_pair (hz : ∀ n, 2 ≤ n → ParticleLaw f C a (Z n s))
    (hC : 0 < C) (ha : 0 < a) (hu : PositiveDensity (u s)) (hm : Measurable (u s))
    (hP : ProbabilityFamily (family Z s))
    (hw : Tendsto (hP.marginalLaw hu (show 0 < 2 by decide)) atTop (𝓝 (hu.productLaw 2))) :
    PairConvergence Z u s := by
  have hx : WeakPairConvergence Z u s := by
    intro J M hJ hc
    let ψ := BoundedContinuousFunction.ofNormedAddCommGroup (Comparison.read J)
      (hc.comp (continuous_extract 0 1)) M (fun V => (Comparison.read_test hJ).bound V)
    have hl := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw ψ
    rw [hu.integral_productLaw] at hl
    have he := hl.congr' (hP.observable hu (by decide : 0 < 2) (Comparison.read J))
    have hg := (he.const_mul (1/2:ℝ)).congr' (marginal_read hz hC ha hJ).symm
    convert hg using 2
    rw [← Comparison.read_tensor hu.mass]
    change (1:ℝ)/2 * _ = 1/2 * (∫ V, Comparison.read J V * tensorDensity (u s) V)
    simp_rw [mul_comm (tensorDensity (u s) _)]
  exact hx.upgrade_entropy
    ⟨hm,fun v => (hu.pos v).le,hu.integrable,hu.mass⟩
    (thermal_density (by positivity : 0 < 1/(2*a)) 0)
    (abs_nonneg (log (C / thermalScale (1/(2*a)))))
    (fun n hn => ⟨(hz n hn).symmetric,Comparison.profile_bound hC ha (hz n hn) hn⟩)

end Continuation.PairLimit
end FengWangKac.Boltzmann
