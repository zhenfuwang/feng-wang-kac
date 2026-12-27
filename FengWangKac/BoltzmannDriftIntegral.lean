import FengWangKac.BoltzmannSectorDrift

/-! # Time-integrated estimates for particle observables and additive tests -/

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

namespace SectorLaw

theorem test_time (hx : SectorLaw S x) (hs : Sector S R)
    (hn : 2 ≤ n) (hw : W.pair.Bounded K) (hΨ : MemLp (S.indicator Ψ) 2) (ht : 0 ≤ t) :
    IntervalIntegrable (fun r => expectation ((particleForm hn hw).flow r x) Ψ)
      volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact (hx.test_continuous hs hn hw hΨ).mono fun _ h => h.1

theorem observable_drift (hx : SectorLaw S x) (hs : Sector S R) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hΦ : SectorObservable S Φ) (hΨ : MemLp (S.indicator Ψ) 2)
    (hc : ∀ V ∈ S, carreMean W Φ V ≤ D * Ψ V) (ht : 0 ≤ t) (s : ℝ) :
    let X := fun r => (particleForm hn hw).flow r x
    s * ((n:ℝ)⁻¹ * (expectation (X t) Φ - expectation x Φ)) ≤
      (∫ r in (0:ℝ)..t, entropyLoss W (X r)) + s^2 * (D *
        ∫ r in (0:ℝ)..t, expectation (X r) Ψ) := by
  intro X
  obtain ⟨hi,he⟩ := hx.test_balance hs hn hw (hΦ.l2 hs) ht
  have hj := (hx.thermal_balance hs hn hw ht).1
  have hk := hx.test_time hs hn hw hΨ ht
  rw [he,add_sub_cancel_left,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hj
      ((hk.const_mul D).const_mul (s^2))]
  refine intervalIntegral.integral_mono_on ht
    (((hi.intervalIntegrable 0 t).const_mul _).const_mul _)
    (hj.add ((hk.const_mul D).const_mul (s^2))) ?_
  intro r hr
  have hv := hx.flow hs hn hw hr.1
  exact hv.drift hs hn hw hΦ hc (hv.integrable_test hΨ) s

theorem moment_test (hs : Sector S R) (hγ : VerySoft γ) :
    MemLp (S.indicator (sampleMean (softMoment γ))) 2 := by
  refine hs.sample_test (continuous_softMoment _).measurable
    (M := (1+R^2)^2) (fun v hv => ?_)
  rw [abs_of_pos (softMoment_pos _ _)]
  exact (softMoment_upper hγ v).trans (pow_le_pow_left₀ (linearEnergy_pos v).le
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hv 2)) 2)

theorem additive_drift (hx : SectorLaw S x) (hs : Sector S R) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hγ : VerySoft γ)
    (hΦ : SectorObservable S (sampleSum g))
    (hc : ∀ V : Configuration n, carreMean W (sampleSum g) V ≤ D * sampleMean (softMoment γ) V)
    (ht : 0 ≤ t) (s : ℝ) :
    let X := fun r => (particleForm hn hw).flow r x
    s * (expectation (X t) (sampleMean g) - expectation x (sampleMean g)) ≤
      (∫ r in (0:ℝ)..t, entropyLoss W (X r)) + s^2 * (D *
        ∫ r in (0:ℝ)..t, expectation (X r) (sampleMean (softMoment γ))) := by
  intro X
  rw [sampleMean_eq,sampleMean_eq,← mul_sub]
  exact hx.observable_drift hs hn hw hΦ (moment_test hs hγ) (fun V _ => hc V) ht s

end SectorLaw

end FengWangKac.Boltzmann
