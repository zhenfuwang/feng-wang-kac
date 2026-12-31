import FengWangKac.BoltzmannPredictSafe
import FengWangKac.BoltzmannHSLxeJensen

/-! # Control the next entropy increment by empirical invariants and mutual information -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}

def devMean (f : Velocity → ℝ) (F : Configuration n → ℝ) :=
  ∫ V, deviation f V * F V

def correction (f g : Velocity → ℝ) (K B : ℝ) (h : i ≠ j) (F : Configuration n → ℝ) :=
  K * (devMean f F + swing surfaceRate h F) + B * pairExcess F g

theorem linear_sqrt (hε : 0 < ε) (hs : 0 ≤ s) (d : ℝ) :
    d*√s ≤ ε + (d^2/(4*ε))*s := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (2*ε - d*√s),congrArg (d^2 * ·) (sq_sqrt hs)]

theorem fine (hf : LogSlice f c C a A L) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ i j : Fin n, ∀ h : i ≠ j,
      RowBound (equilibriumDensity f) δ ε i (correction f (equilibriumDensity f) K B h) := by
  obtain ⟨K,hK,hu⟩ := one_site hf hδ (half_pos hε)
  let d := K * (4*surface.real univ)
  let B := d^2/(4*(ε/2))
  let g := equilibriumDensity f
  have hg : PositiveDensity g := thermal_density (heat_pos hf) _
  have hm : Measurable g := (continuous_thermal _ _).measurable
  refine ⟨K,hK,B,by unfold B; positivity,?_⟩
  intro n i j h F J hs hF hJ hc hi
  have hn : 2 ≤ n := by
    by_contra! hn
    apply h
    apply Fin.ext
    omega
  obtain ⟨u,v,hq⟩ := profile_exists hs hF hg hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := row_fields hs hF hg hJ hc hi (site_profile hq hs (positive_count i) i)
  have hh := hu _ _ (single_law hq hm) (sqrt_nonneg _) h₁ h₂
  rw [h₄,sq_sqrt hJ,h₃] at hh
  have hd := profile_deviation hq hm hδ h₂ f
  have hj := profile_defect hq hm h
  have hl := linear_sqrt (half_pos hε) hq.info_nonneg d
  have hp : 0 ≤ marginalMean F i (weight δ) := by
    rw [← h₃]
    exact integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg (bracket_pos v).le _)
      (hq.single_nonneg v)
  have hb := mul_le_mul_of_nonneg_left (add_le_add hd hj) hK
  change blockD F g 1 ≤ ε * (1 + J + marginalMean F i (weight δ)) +
    (K * ((∫ Y, deviation f Y * F Y) + swing surfaceRate h F) + B * pairExcess F g)
  dsimp only [g,B,d] at *
  linarith only [hh,hb,hl,mul_nonneg hε.le hJ,mul_nonneg hε.le hp]

end Late
end FengWangKac.Boltzmann
