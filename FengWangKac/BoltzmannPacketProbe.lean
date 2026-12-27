import FengWangKac.BoltzmannPacketVariation

/-! # Testing the short-time expansion between inner and outer velocity regions -/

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

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}

structure Cover (ψ : Velocity → ℝ) (S U : Set Velocity) (A : ℝ) : Prop extends UnitTest ψ U where
  one : ∀ v ∈ S, ψ v = 1
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  curvature : Curvature ψ A

theorem Cover.integrable [IsFiniteMeasure μ] (hc : Cover ψ H₁ H₂ A) : Integrable ψ μ :=
  Integrable.of_bound hc.smooth.continuous.aestronglyMeasurable 1 <|
    ae_of_all _ fun v => (Real.norm_of_nonneg (hc.bounds v).1).trans_le (hc.bounds v).2

theorem Cover.minor [IsFiniteMeasure μ] (hc : Cover ψ H₁ H₂ A) (hm : MeasurableSet H₁) :
    μ.real H₁ ≤ ∫ v, ψ v ∂μ := by
  have h : (∫ v, H₁.indicator (fun _ => (1:ℝ)) v ∂μ) ≤ ∫ v, ψ v ∂μ := by
    refine integral_mono ((integrable_const _).indicator hm) hc.integrable ?_
    intro v
    by_cases hv : v ∈ H₁
    · rw [indicator_of_mem hv,hc.one _ hv]
    rw [indicator_of_notMem hv]
    exact (hc.bounds v).1
  rwa [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at h

theorem Cover.major [IsFiniteMeasure μ] (hc : Cover ψ H₁ H₂ A) (hm : MeasurableSet H₂) :
    (∫ v, ψ v ∂μ) ≤ μ.real H₂ := by
  have h : (∫ v, ψ v ∂μ) ≤ ∫ v, H₂.indicator (fun _ => (1:ℝ)) v ∂μ := by
    refine integral_mono hc.integrable ((integrable_const _).indicator hm) ?_
    intro v
    by_cases hv : v ∈ H₂
    · rw [indicator_of_mem hv]
      exact (hc.bounds v).2
    rw [indicator_of_notMem hv,not_not.mp (mt (hc.support v) hv)]
  rwa [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at h

theorem Cover.two (hc : Cover ψ H₁ H₂ A) : ContDiff ℝ 2 ψ :=
  hc.smooth.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))

theorem Early.probe (he : Early b γ curve μ T L D) (hb : PowerAngles b β ν₀ (π/2) l K)
    (hγ : VerySoft γ) (hr : 0 < R) (ht : t ∈ Icc 0 T) (ht' : t ≤ 1)
    (h₁ : MeasurableSet H₁) (h₂ : MeasurableSet H₂) (hh : H₂ ⊆ separated (7*R/10))
    (hc : Cover ψ H₁ H₂ (A*R^2)) (ha : 0 ≤ A) (hi : μ.real H₂ ≤ tiny R)
    (hb₁ : A*rowCost b γ D ≤ B) (hb₂ : 2*(A*rowCost b γ D)*L ≤ B) :
    Probe μ (curve t) b γ R t B H₁ H₂ := by
  haveI := he.initial_prob
  haveI := he.probability _ ht
  have hμ := he.bounded 0 ⟨le_rfl,he.time.le⟩
  rw [he.initial] at hμ
  have hV := variation_rows hμ hb.folded hγ hc.two hc.curvature
  have hs := hV.above (show A*R^2*rowCost b γ D ≤ B*R^2 by
    linarith only [mul_le_mul_of_nonneg_right hb₁ (sq_nonneg R)])
  refine ⟨_,variation_response hb hr hh h₂ hc.toUnitTest hc.two hc.curvature γ,hs,?_⟩
  have hu := (abs_le.mp (he.taylor hb.folded hγ ht hc.smooth hc.compact hc.curvature)).2
  have hx : meanPair (variation b γ ψ) μ μ ≤ meanPair (above (variation b γ ψ)) μ μ :=
    integral_mono hV.integrable hs.integrable (fun _ => le_max_left _ _)
  have hrw : t ≤ √t := le_sqrt_of_sq_le (by nlinarith [ht.1])
  have hB := (mul_nonneg ha (rowCost_pos b γ hμ.nonneg).le).trans hb₁
  have ht₀ := ht.1
  unfold errorCost
  linarith only [hc.minor (μ := curve t) h₁,(hc.major h₂).trans hi,hu,
    mul_le_mul_of_nonneg_left hx ht₀,
    mul_le_mul_of_nonneg_right hb₂ (show 0 ≤ R^2*t^2 by positivity),
    mul_le_mul_of_nonneg_left hrw (show 0 ≤ B*R^2*t by positivity)]

end Packets

end FengWangKac.Boltzmann
