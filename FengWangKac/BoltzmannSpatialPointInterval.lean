import FengWangKac.BoltzmannSpatialPointBounds

/-! # Absolute pointwise Boltzmann dynamics on every regular compact interval -/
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
open Comparison

open Partial Partial.Smoothing

theorem enlarge (ht : s ≤ t) (h : Icc s t ⊆ smoothTimes u) :
    ∃ a c, 0 < a ∧ a < s ∧ t < c ∧ Icc a c ⊆ smoothTimes u := by
  have ho := WeightedEndpoint.regular_open u
  obtain ⟨d,hd,h₁⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (h (left_mem_Icc.mpr ht)))
  obtain ⟨e,he,h₂⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (h (right_mem_Icc.mpr ht)))
  have hh : s-d ∈ smoothTimes u := h₁ (by rw [mem_closedBall,Real.dist_eq,abs_le]; constructor <;> linarith)
  refine ⟨s-d,t+e,hh.1,sub_lt_self _ hd,lt_add_of_pos_right _ he,?_⟩
  intro z hz
  rcases le_total z s with ha|ha
  · exact h₁ (by rw [mem_closedBall,Real.dist_eq,abs_le]; constructor <;> linarith [hz.1])
  rcases le_total z t with hc|hc
  · exact h ⟨ha,hc⟩
  exact h₂ (by rw [mem_closedBall,Real.dist_eq,abs_le]; constructor <;> linarith [hz.2])

/-- Every compact interval of regular times has one constant for the density,
the collision integral and both spacetime moduli, uniform in all velocities.
The time derivatives at the two endpoints are two-sided. -/
theorem closed_intervals (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    ∃ δ ∈ Ioo ν₀ 1, ∀ {s t : ℝ}, s ≤ t → Icc s t ⊆ smoothTimes u →
      ∃ K ≥ (1:ℝ), Pointwise b γ ν₀ δ u (Icc s t) K := by
  obtain ⟨δ,hd,h⟩ := above hl hb hu
  refine ⟨δ,hd,?_⟩
  intro s t ht he
  obtain ⟨a,c,ha,hs,hc,hh⟩ := enlarge ht he
  obtain ⟨K,hK,hp⟩ := on_open hl hb ha.le hd (h ha (by linarith) hh)
  exact ⟨K,hK,hp.restrict (Icc_subset_Ioo hs hc)⟩

theorem global_floor (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    ∃ c > (0:ℝ), ∃ A > (0:ℝ), ∀ t ∈ smoothTimes u, ∀ x, bell c A x ≤ field u t x := by
  obtain ⟨c,A,h⟩ := CompactChaos.uniform_floor S φ hb
  obtain ⟨δ,hd,h₀⟩ := above hl hb hu
  refine ⟨c,(h 0 le_rfl).amplitude,A,(h 0 le_rfl).exponent,?_⟩
  intro t ht x
  have hp : 0 < t := ht.1
  obtain ⟨M,hM⟩ := h₀ hp le_rfl (by simpa)
  have hc := (hM t (left_mem_Icc.mpr le_rfl)).cont (hb.exponent.1.trans hd.1)
  have he : (fun v => max (bell c A v) (field u t v)) =ᵐ[volume] field u t := by
    filter_upwards [Partial.Smoothing.version_eq hl hp.le,value_ae (hl.density t hp.le)]
      with v hv hv'
    exact max_eq_right (((h t hp.le).lower v).trans_eq (hv.trans hv'.symm))
  have hb' : Continuous (bell c A) := by unfold bell; fun_prop
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq he (hb'.max hc) hc) x)

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
