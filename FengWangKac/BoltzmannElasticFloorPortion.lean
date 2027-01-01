import FengWangKac.BoltzmannHSEcnEstimate

/-! # Reserving only a positive fraction of the partner ball -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
namespace Portion

def good (f : Velocity → ℝ) (κ : ℝ) (x : Velocity) :=
  background x ∩ {w | κ ≤ f w}

/-- Only a volume fraction of each of two fixed balls has to be occupied. -/
def Reservoir (f : Velocity → ℝ) (κ : ℝ) :=
  ∀ x, π*4/3*(1/2:ℝ)^3/2 ≤ volume.real (good f κ x)

theorem good_meas (hf : Density f) (κ : ℝ) (x : Velocity) : MeasurableSet (good f κ x) :=
  measurableSet_closedBall.inter (measurableSet_le measurable_const hf.measurable)

def removed (f : Velocity → ℝ) (κ l ν₀ K r Z : ℝ) (x : Velocity) :=
  (good f κ x).indicator (fun _ => bandFloor l ν₀ * (K*r)^(-ν₀) * Z)

theorem removed_int (hf : Density f) (κ l ν₀ K r Z : ℝ) (x : Velocity) :
    Integrable (removed f κ l ν₀ K r Z x) := by
  refine IntegrableOn.integrable_indicator ?_ (good_meas hf κ x)
  exact integrableOn_const (measure_ne_top_of_subset inter_subset_left
    (measure_closedBall_lt_top (x := center x) (r := 1/2)).ne)

theorem removed_bound (hf : Density f) (hw : Reservoir f κ) (hl : 0 < l)
    (hd : d < 1) (hs : 0 < K*r) (hZ : 0 ≤ Z) (ν₀ : ℝ) (x : Velocity) :
    negative l ν₀ / 2 * (K*r)^(-ν₀) * Z ≤
      (∫ w in (closedBall x d)ᶜ, removed f κ l ν₀ K r Z x w) := by
  have he : (∫ w in closedBall x d, removed f κ l ν₀ K r Z x w) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw'
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hw'
    have hh : w ∉ good f κ x := fun h =>
      hd.not_ge ((background_geometry h.1).2.1.trans hw')
    exact indicator_of_notMem hh _
  have hi := integral_add_compl (s := closedBall x d) measurableSet_closedBall
    (removed_int hf κ l ν₀ K r Z x)
  rw [he,zero_add] at hi
  rw [hi,removed,integral_indicator (good_meas hf κ x),setIntegral_const,smul_eq_mul,negative]
  have hp := bandFloor_pos hl ν₀
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (hw x) (by positivity))

end Portion
end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
