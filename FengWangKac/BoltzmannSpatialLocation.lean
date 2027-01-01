import FengWangKac.BoltzmannSpatialDamping

/-! # Localization of contact points using polynomial moments -/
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

def Exterior (f : Velocity → ℝ) (r X Y : ℝ) : Prop :=
  ∀ ψ, Probe r ψ → ∀ x, X < 1+‖x‖ → sample ψ f x ≤ Y

theorem weighted_sample (hd : Density f) (hp : Probe r ψ) (hr : r ≤ 1)
    (hm : Expected volume (Relaxation.weight n f) B) (x : Velocity) :
    (1+‖x‖)^n * sample ψ f x ≤ 4^n * B := by
  rw [sample,← integral_const_mul]
  refine (integral_mono ((hp.int hd x).const_mul _)
    (hm.integrable.const_mul ((4:ℝ)^n)) ?_).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hm.le (by positivity))
  intro v
  dsimp only
  rw [Relaxation.weight,← mul_assoc,← mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (hd.nonneg v)
  rcases le_total (2*r) ‖v-x‖ with hv|hv
  · rw [hp.zero _ hv,mul_zero]
    exact pow_nonneg (mul_nonneg (by norm_num) (bracket_pos _).le) _
  have ht : ‖x‖ ≤ ‖v-x‖+‖v‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  refine (mul_le_of_le_one_right (by positivity) ((le_abs_self _).trans (hp.bound _))).trans ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_le_bracket v,bracket_ge_one v]) _

theorem exterior (hd : Density f) (hr : r ≤ 1) (hm : Expected volume (Relaxation.weight n f) B)
    (hX : 1 ≤ X) (hY : 0 ≤ Y) (h : 4^n * B ≤ X^n * Y) : Exterior f r X Y := by
  intro ψ hp x hx
  refine le_of_mul_le_mul_left ?_ (show 0 < (1+‖x‖)^n by positivity)
  exact (weighted_sample hd hp hr hm x).trans (h.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx.le _) hY))

theorem localized_top (hp : Probe r ψ) (hc : Exterior f r X Y)
    (hY : 0 ≤ Y) (hx : Top X ψ f x) (ht : Y < tapered X ψ f x) :
    1+‖x‖ ≤ X ∧ gate X x = 1 ∧ ∀ y, sample ψ f y ≤ sample ψ f x := by
  have h₁ : 1+‖x‖ ≤ X := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (hc ψ hp x h) (gate_nn X x)
    exact ht.not_ge (hh.trans (mul_le_of_le_one_left hY (gate_le _ _)))
  have h₂ : gate X x = 1 := by rw [gate,loc_one (by linarith : ‖x‖ ≤ X-1),one_pow]
  refine ⟨h₁,h₂,fun y => ?_⟩
  rw [tapered,h₂,one_mul] at ht
  rcases lt_or_ge X (1+‖y‖) with hy|hy
  · exact (hc ψ hp y hy).trans ht.le
  have hh := hx.maximal y
  rw [tapered,tapered,h₂,gate,loc_one (by linarith : ‖y‖ ≤ X-1),one_pow,one_mul,one_mul] at hh
  exact hh

theorem unlocalized (hd : Density f) (hp : Probe r ψ) (hc : Exterior f r X Y)
    (hX : 1 ≤ X) (ht : height X ψ f ≤ Y) (x : Velocity) : sample ψ f x ≤ Y := by
  rcases lt_or_ge X (1+‖x‖) with hx|hx
  · exact hc _ hp _ hx
  have h := (at_height hd hp hX x).trans ht
  rwa [tapered,gate,loc_one (by linarith : ‖x‖ ≤ X-1),one_pow,one_mul] at h

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
