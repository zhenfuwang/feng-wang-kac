import FengWangKac.BoltzmannSpatialParameters

/-! # Spatial decay after a fixed positive waiting time -/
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

theorem Coupled.wait (hs : Coupled b γ l ν₀ c M δ q R X K r Y d)
    (hl : S.Limit φ u) (hc : 0 < c) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : Slab u s t c M δ) (ha : 0 ≤ s) (ht : s ≤ t)
    (he : ∀ a ∈ Icc s t, Exterior (u a) r X (Y/2))
    (hw : exp (-(d*(t-s))) ≤ Y) (hh : ‖h‖ ≤ r) :
    maximum X (LocalMass.gap r h) u t ≤ Y := by
  have hp := probe_gap hs.radius hh
  have hm := maximum_lip hl hp hs.high
  have hi : Icc s t ⊆ Ici (0:ℝ) := fun _ h => ha.trans h.1
  have hj : Ioc s t ⊆ Ioi (0:ℝ) := fun _ h => ha.trans_lt h.1
  refine CapMass.wait_bound ht (hm.mono hi) (fun a h => ?_) hs.positive.le hs.level.le ?_ ?_
  · have hf := hl.density a (hi h)
    rw [maximum,abs_of_nonneg (height_nn hf hp hs.high)]
    exact height_unit hf hp hs.high
  · filter_upwards [ae_mono (Measure.restrict_mono hj le_rfl) (maximum_ae hl hp hs.high),
      ae_restrict_mem measurableSet_Ioc] with a h ha' hY
    obtain ⟨x,hx,hd⟩ := h
    have h₁ := Ioc_subset_Icc_self ha'
    rw [maximum,hx.height_eq] at hY
    rw [hd.deriv,maximum,hx.height_eq]
    exact hs.drift (hu a h₁) hc S.soft hb hh (hl.difference_integrable (hi h₁))
      (he a h₁) hx hY
  exact (mul_le_of_le_one_right (exp_pos _).le (height_unit (hl.density s ha) hp hs.high)).trans hw

theorem Coupled.gain (hs : Coupled b γ l ν₀ c M δ q R X K r Y d)
    (hl : S.Limit φ u) (hc : 0 < c) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : Slab u s t c M δ) (ha : 0 ≤ s) (ht : s ≤ t)
    (he : ∀ a ∈ Icc s t, Exterior (u a) r X (Y/2))
    (hw : exp (-(d*(t-s))) ≤ Y) (hx : ‖x-y‖ ≤ r) :
    |sample (cone r) (u t) x - sample (cone r) (u t) y| ≤ Y := by
  have hf := hl.density _ (ha.trans ht)
  have h₁ : Exterior (u t) r X Y := fun ψ hp z hz =>
    (he t (right_mem_Icc.mpr ht) ψ hp z hz).trans (half_le_self hs.level.le)
  have h₂ (x y : Velocity) (hh : ‖y-x‖ ≤ r) :
      sample (cone r) (u t) x - sample (cone r) (u t) y ≤ Y := by
    rw [← gap_sample hf hs.radius x y]
    exact unlocalized hf (probe_gap hs.radius hh) h₁ hs.high (hs.wait hl hc hb hu ha ht he hw hh) x
  exact abs_sub_le_iff.mpr ⟨h₂ x y (by rwa [norm_sub_rev]),h₂ y x hx⟩

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
