import FengWangKac.BoltzmannSpatialPointHolder

/-! # The exact loss of angular order in the spatial modulus -/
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

def grazing (δ r : ℝ) := (Ioc (0:ℝ) r).indicator (fun s => s^δ)

theorem grazing_cost (hb : PowerAngles b β ν₀ (π/2) l D) (hd : ν₀ < δ)
    (hr : r ∈ Ioc (0:ℝ) 1) :
    Expected (angleMeasure b) (grazing δ r) (D/(δ-ν₀)*r^(δ-ν₀)) := by
  have hm : Measurable (grazing δ r) := (measurable_id.pow_const δ).indicator measurableSet_Ioc
  refine ⟨(hb.moment hd).indicator measurableSet_Ioc,?_⟩
  have hh : Ioc (0:ℝ) r ⊆ Ioc 0 (π/2) :=
    Ioc_subset_Ioc le_rfl (by linarith [hr.2,two_le_pi])
  have he : (fun s => β s*grazing δ r s) = (Ioc (0:ℝ) r).indicator (fun s => β s*s^δ) := by
    funext s
    by_cases h : s ∈ Ioc (0:ℝ) r <;> simp [grazing,h]
  rw [← LocalMass.bend_integral b (Boltzmann.incoming (0,0)) hm,LocalMass.bend_formula hb _ hm,
    he,integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset hh]
  exact Flow.angular_integral hb hd hr.1 hr.2

def angularFee (D ν₀ δ : ℝ) := D/(δ-ν₀)+Modulus.angularConstant D ν₀

theorem angularFee_pos (hb : PowerAngles b β ν₀ (π/2) l D) (hd : ν₀ < δ) (hu : ν₀ < 1) :
    0 < angularFee D ν₀ δ :=
  add_pos (div_pos hb.upper_pos (sub_pos.mpr hd))
    (Modulus.angularConstant_pos hb.upper_pos ⟨hb.exponent.1,hu⟩)

theorem capped_moment (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : ν₀ < δ) (hu : ν₀ < 1) (hr : r ∈ Ioc (0:ℝ) 1) :
    Expected (angleMeasure b) (fun s => min (s^δ) (r^δ)) (angularFee D ν₀ δ * r^(δ-ν₀)) := by
  have hp := hr.1
  have ha : Expected (angleMeasure b) (fun s => min s r)
      (Modulus.angularConstant D ν₀ * r^(1-ν₀)) :=
    ⟨(firstMoment hb hu).integrable hp.le,Modulus.power hb hu hp⟩
  have he := (grazing_cost hb hd hr).add (ha.scale (by positivity : 0 ≤ r^(δ-1)))
  refine (he.mono_ae (by fun_prop) ?_ ?_).trans (le_of_eq ?_)
  · filter_upwards [angleMeasure_range hb.folded] with s hs
    exact le_min (Real.rpow_nonneg hs.1.le _) (by positivity)
  · filter_upwards [angleMeasure_range hb.folded] with s hs
    rcases le_total s r with h|h
    · rw [grazing,indicator_of_mem (show s ∈ Ioc (0:ℝ) r from ⟨hs.1,h⟩)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg
        (by positivity) (le_min hs.1.le hp.le)))
    refine (min_le_right _ _).trans (le_add_of_nonneg_of_le ?_ ?_)
    · exact indicator_nonneg (fun _ hu' => Real.rpow_nonneg hu'.1.le δ) _
    rw [min_eq_right h,Real.rpow_sub hp,Real.rpow_one,div_mul_cancel₀ _ hp.ne']
  rw [angularFee,add_mul,mul_left_comm (r^(δ-1)),← Real.rpow_add hp,
    show δ-1+(1-ν₀) = δ-ν₀ by ring]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
