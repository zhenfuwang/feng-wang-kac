import FengWangKac.BoltzmannUniformResponse

/-! # Transverse probabilities and local ball probabilities for bounded collision rates -/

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

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

open Packets

def probeCost (L : ℝ) := max (2*L) (6*L^2)

theorem probeCost_nonneg (L : ℝ) : 0 ≤ probeCost L :=
  (show 0 ≤ 6*L^2 by positivity).trans (le_max_right _ _)

theorem Equation.probe (e : Equation W curve) (h : Clock W L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hd : ∀ z, W z ≤ full b γ z)
    (hr : 1 ≤ R) (ht : t ∈ Icc 0 1)
    (h₁ : MeasurableSet H₁) (h₂ : MeasurableSet H₂) (hh : H₂ ⊆ separated (7*R/10))
    (hc : Cover ψ H₁ H₂ A) (hi : (curve 0).real H₂ ≤ tiny R) :
    Probe (curve 0) (curve t) b γ R t (probeCost L) H₁ H₂ := by
  haveI := e.prob 0 le_rfl
  haveI := e.prob t ht.1
  have hm := hc.smooth.continuous.measurable
  have hu (v) : ‖ψ v‖ ≤ 1 := (Real.norm_of_nonneg (hc.bounds v).1).trans_le (hc.bounds v).2
  have hg := h.response hb hd (zero_lt_one.trans_le hr) hh h₂ hm hu hc.toUnitTest
  have hB := probeCost_nonneg L
  have he := le_mul_of_one_le_right hB (one_le_pow₀ hr (n := 2))
  have hs := (h.both_rows (μ := curve 0) hm hu).above ((le_max_left _ _).trans he)
  refine ⟨_,hg,hs,?_⟩
  have hx := h.above_drift (μ := curve 0) hm hu
  have ht' := ht.1
  have hh' : t ≤ √t := le_sqrt_of_sq_le (by nlinarith [ht.2])
  have htay := (abs_le.mp (e.taylor h ⟨ψ,hm,hu⟩ ht')).2
  simp only [meanTest] at htay
  unfold errorCost
  linarith only [hc.minor (μ := curve t) h₁,(hc.major h₂).trans hi,htay,
    mul_le_mul_of_nonneg_left hx ht',
    mul_le_mul_of_nonneg_right ((le_max_right (2*L) (6*L^2)).trans he) (sq_nonneg t),
    mul_le_mul_of_nonneg_left hh' (show 0 ≤ probeCost L*R^2*t by positivity)]

theorem Equation.expansion (e : Equation W curve) (h : Clock W L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hd : ∀ z, W z ≤ full b γ z)
    (hr : 100 ≤ R) (ht : t ∈ window R) (hi : (curve 0).real (separated (R/2)) ≤ tiny R) :
    Expansion (curve 0) (curve t) b γ R t (probeCost L) := by
  haveI := e.prob 0 le_rfl
  obtain ⟨_,_,hc⟩ := uniform_tests
  have hr' : 1 ≤ R := by linarith
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨(time_bounds ht).1.le,(time_bounds ht).2⟩
  have hm : (curve 0).real (separated (7*R/10)) ≤ tiny R :=
    (measureReal_mono (high_subset (by linarith : 0 < R))).trans hi
  obtain ⟨h₁,h₂⟩ := hc R hr'
  refine ⟨e.probe h hb hd hr' ht' (zone_meas R) (separated_meas _) (Subset.refl _) h₁ hm,?_⟩
  intro z hz
  exact e.probe h hb hd hr' ht' measurableSet_closedBall measurableSet_closedBall
    (outer_high hr hz) (h₂ z) ((measureReal_mono (outer_high hr hz)).trans hm)

end Uniformization

end FengWangKac.Boltzmann
