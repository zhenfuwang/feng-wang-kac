import FengWangKac.BoltzmannSpatialBand

/-! # A coercive bound at a spatial maximum of the cone difference -/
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

def force (c l ν₀ : ℝ) := Continuation.bandCost l 1 ν₀ * (c/8^3 * (core/2))

def damping (c l ν₀ X K r : ℝ) := force c l ν₀ / X^3 * (K*r)^(-ν₀)

theorem force_pos (hc : 0 < c) (hl : 0 < l) (ν₀ : ℝ) : 0 < force c l ν₀ :=
  mul_pos (bandCost_pos hl zero_lt_one ν₀) (mul_pos (by positivity) (half_pos core_pos))

theorem mass_band (hb : PowerAngles b β ν₀ (π/2) l D) (hd : 0 < d) (ha : 2*d ≤ π/2) :
    angleMeasure b (Continuation.band d) ≠ ⊤ ∧
      Continuation.bandCost l 1 ν₀ * d^(-ν₀) ≤ (angleMeasure b).real (Continuation.band d) := by
  have hh := peak_band hb zero_lt_one (inv_pos.mpr hd) (by rw [one_div,inv_inv]; exact ha)
  rw [one_div,inv_inv,Real.inv_rpow hd.le,← Real.rpow_neg hd.le] at hh
  exact hh

theorem damped (hf : Profile f M δ) (hr : 0 < r)
    (hX : 1+‖x‖ ≤ X) (hK : 1 ≤ K) (hh : ‖h‖ ≤ r)
    (hc : 0 < c) (hl : ∀ w, ‖w‖ ≤ 10 → c ≤ f w) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (ha : 2*(K*r) ≤ π/2)
    (hx : ∀ y, sample (LocalMass.gap r h) f y ≤ sample (LocalMass.gap r h) f x)
    (h₀ : 0 ≤ sample (LocalMass.gap r h) f x)
    (hz : spread M δ X K r ≤ core/2 * sample (LocalMass.gap r h) f x) :
    (∫ z, motion γ (LocalMass.gap r h) f x z.1 z.2 ∂angular b) ≤
      -(damping c l ν₀ X K r * sample (LocalMass.gap r h) f x) := by
  let ψ := LocalMass.gap r h
  have hi := (main_term hf (probe_gap hr hh) (firstMoment hb hu) hγ x).1
  have hX' : 0 < X := by linarith [norm_nonneg x]
  have hk : 0 < K*r := by positivity
  obtain ⟨hn,he⟩ := mass_band hb hk ha
  let E := Continuation.band (K*r)
  let W := c/(8*X)^3 * (core/2 * sample ψ f x)
  have hw : 0 ≤ W :=
    mul_nonneg (by positivity) (mul_nonneg (half_pos core_pos).le h₀)
  have hm : MeasurableSet E := measurableSet_Ioc
  have hj : IntegrableOn (fun _ => -W) E (angleMeasure b) := integrableOn_const hn
  refine (integral_prod _ hi).trans_le ?_
  refine (integral_mono_ae hi.integral_prod_left (hj.integrable_indicator hm) ?_).trans ?_
  · filter_upwards [hi.prod_right_ae] with s hs
    by_cases hs' : s ∈ E
    · rw [indicator_of_mem hs']
      exact band_decrease hf hr hX hK hh hc hl hγ ha hs' hx hz hs
    rw [indicator_of_notMem hs']
    exact integral_nonpos fun _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (hf.nonneg _)) (sub_nonpos.mpr (hx _))
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_neg,neg_le_neg_iff]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he hw)
  unfold damping force W ψ
  ring

theorem spatial_drift (hf : Profile f M δ) (hr : 0 < r)
    (hX : 1+‖x‖ ≤ X) (hK : 1 ≤ K) (hh : ‖h‖ ≤ r)
    (hc : 0 < c) (hl : ∀ w, ‖w‖ ≤ 10 → c ≤ f w) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (ha : 2*(K*r) ≤ π/2)
    (hx : ∀ y, sample (LocalMass.gap r h) f y ≤ sample (LocalMass.gap r h) f x)
    (h₀ : 0 ≤ sample (LocalMass.gap r h) f x)
    (hz : spread M δ X K r ≤ core/2 * sample (LocalMass.gap r h) f x)
    (hR : R ∈ Ioc (0:ℝ) 1) (hq : q ∈ Icc δ 1) (hν : ν₀ < q)
    (hg : g =ᵐ[volume] f) (hi : Integrable (Viscosity.difference g) (full b γ).law) :
    sample (LocalMass.gap r h) (flux b γ g) x +
      damping c l ν₀ X K r * sample (LocalMass.gap r h) f x ≤ cost b γ M δ q R r := by
  have hm := damped hf hr hX hK hh hc hl hγ hb hu ha hx h₀ hz
  have he := (abs_le.mp (freeze hf (probe_gap hr hh) hb hγ hR hq hν hg hi x)).2
  linarith only [hm,he]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
