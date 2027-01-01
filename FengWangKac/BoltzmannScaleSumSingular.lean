import Mathlib.Analysis.PSeries
import FengWangKac.BoltzmannScaleSumObserved

/-! # Nullity of the singular times for measures with critical logarithmic growth -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}

open Partial

theorem regular_ae [IsFiniteMeasure μ] (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hH : 0 < H) (hW : ∀ i, 0 < W i) (ha : Antitone W)
    (hd : ¬ Summable W) (hμ : Growth μ ν₀ (-2-γ-ν₀) H C W) :
    ∀ᵐ T ∂μ, 0 < T → LocallyBounded u T := by
  have hn := hb.exponent.1
  have hj : 0 < 3/ν₀ := by positivity
  have hu : ν₀ < 1 := by linarith only [S.soft.1,hc]
  obtain ⟨δ,hδ,hh⟩ := Accumulated.criterion hl hb hc hH
  have h (n : ℕ) := observed_summable hl hb hu hj (Nat.cast_nonneg n) hW hμ
  filter_upwards [ae_all_iff.mpr h] with T ht
  intro hT
  obtain ⟨n,hn'⟩ := exists_nat_gt T
  have hs : Summable (fun i => W i * Accumulated.cost u γ (3/ν₀) ν₀ T H i) :=
    (ht n).congr (fun i => observed_eq ⟨hT,hn'.le⟩ hH i)
  exact (hh T hT).mp (sparse (fun i => (hW i).le) ha hd
    (Accumulated.cost_nn hl hj hT.le hH) hs hδ)

/-- The weights in the interval growth condition can be any positive
decreasing sequence with divergent series. -/
theorem singular_null [IsFiniteMeasure μ] (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hH : 0 < H) (hW : ∀ i, 0 < W i) (ha : Antitone W)
    (hd : ¬ Summable W) (hμ : Growth μ ν₀ (-2-γ-ν₀) H C W) : μ (singular u) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [regular_ae hl hb hc hH hW ha hd hμ] with T ht
  exact fun h => h.2 (ht h.1)

/-- At the angular time scale, a finite measure may have an extra
logarithm in its growth bound and still give zero mass to the singular set. -/
theorem logarithmic [IsFiniteMeasure μ] (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hH : 0 < H)
    (hμ : ∀ i : ℕ, ∀ s : ℝ, μ.real (Ico s (s+H*dy i^ν₀)) ≤
      C*dy i^(-2-γ-ν₀)*(i+1:ℝ)) : μ (singular u) = 0 := by
  refine singular_null (W := fun i : ℕ => 1/(i+1:ℝ)) (C := C) hl hb hc hH
    (fun i => by positivity) (fun i k h => ?_) ?_ ?_
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop
  intro i s
  dsimp only
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  exact hμ i s

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
