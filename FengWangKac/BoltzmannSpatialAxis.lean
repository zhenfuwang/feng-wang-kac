import FengWangKac.BoltzmannSpatialEvent

/-! # Averaging over frames fixing an arbitrary unit vector -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}

def around (e : Direction) : Subgroup Frame where
  carrier := {V | frameMap V e = e}
  one_mem' := rfl
  mul_mem' := by
    intro V W hv hw
    change frameMap V e = e at hv
    change frameMap W e = e at hw
    change frameMap (V*W) e = e
    rwa [frame_mul,hw]
  inv_mem' := by
    intro V hv
    change frameMap V e = e at hv
    change frameMap V⁻¹ e = e
    apply (frameMap V).injective
    rw [← frame_mul,mul_inv_cancel,hv]
    rfl

theorem around_closed (e : Direction) : IsClosed (around e : Set Frame) :=
  isClosed_eq (frame_apply_continuous.comp (continuous_id.prodMk continuous_const)) continuous_const

instance around_compact (e : Direction) : CompactSpace (around e) :=
  isCompact_iff_compactSpace.mp (around_closed e).isCompact

instance around_nonempty (e : Direction) : Nonempty (around e) := ⟨1⟩

def roll (e : Direction) : Measure (around e) := Measure.haarMeasure ⊤

instance roll_prob (e : Direction) : IsProbabilityMeasure (roll e) := by
  constructor
  rw [roll,← TopologicalSpace.PositiveCompacts.coe_top,Measure.haarMeasure_self]

instance roll_left (e : Direction) : (roll e).IsMulLeftInvariant := by
  unfold roll
  infer_instance

theorem axis_frame (e σ : Direction) : ∃ V : Frame, frameMap V e = σ := by
  obtain ⟨R,hR⟩ := move_axis e σ
  obtain ⟨V,hV⟩ := frame_surjective R
  exact ⟨V,by rwa [hV]⟩

def align (e σ : Direction) := (axis_frame e σ).choose

theorem aligned (e σ : Direction) : frameMap (align e σ) e = σ :=
  (axis_frame e σ).choose_spec

theorem around_mul (he : frameMap V e = frameMap W e) :
    ∃ A : around e, V = W * (A:Frame) := by
  refine ⟨⟨W⁻¹ * V,?_⟩,by simp⟩
  change frameMap (W⁻¹*V) e = e
  rw [frame_mul,he,← frame_mul,inv_mul_cancel]
  rfl

def average (χ : Velocity → ℝ) (e : Direction) (d : ℝ) (V : Frame) :=
  ∫ A : around e, χ (d • frameMap (V*A) pole) ∂roll e

theorem average_eq (he : frameMap V e = frameMap W e) (χ : Velocity → ℝ) (d : ℝ) :
    average χ e d V = average χ e d W := by
  obtain ⟨A,rfl⟩ := around_mul he
  unfold average
  simp_rw [mul_assoc]
  exact integral_mul_left_eq_self (μ := roll e) (fun B => χ (d • frameMap (W*B) pole)) A

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
