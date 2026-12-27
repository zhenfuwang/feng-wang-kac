import FengWangKac.BoltzmannScatteringMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Positive angular regularization at grazing collisions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

structure PowerAngles (b : Angular) (β : ℝ → ℝ) (ν θ c C : ℝ) : Prop where
  folded : b.Folded
  measurable : Measurable β
  exponent : ν ∈ Ioo (0:ℝ) 2
  angle : θ ∈ Ioc (0:ℝ) (π/2)
  lower_pos : 0 < c
  upper_pos : 0 < C
  marginal : (angleMeasure b).restrict (Ioc 0 θ) =
    (volume.restrict (Ioc 0 θ)).withDensity (fun s => ENNReal.ofReal (β s))
  lower : ∀ s ∈ Ioc 0 θ, c * s^(-1-ν) ≤ β s
  upper : ∀ s ∈ Ioc 0 θ, β s ≤ C * s^(-1-ν)

def grazingTilt (ν θ ε s : ℝ) :=
  if s ∈ Ioc 0 θ then s^(1+ν) / (s+ε)^(1+ν) else 1

def regularAngles (b : Angular) (ν θ ε : ℝ) :=
  (angleMeasure b).withDensity (fun s => ENNReal.ofReal (grazingTilt ν θ ε s))

def grazingDensity (β : ℝ → ℝ) (ν θ ε s : ℝ) := β s * grazingTilt ν θ ε s

@[fun_prop] theorem grazingTilt_measurable (ν θ ε : ℝ) : Measurable (grazingTilt ν θ ε) :=
  Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const

theorem grazingTilt_pos (hε : 0 < ε) (ν θ s : ℝ) : 0 < grazingTilt ν θ ε s := by
  unfold grazingTilt
  split
  · rename_i h
    have hs := h.1
    positivity
  exact one_pos

theorem grazingTilt_le (hε : 0 < ε) (hν : 0 < ν) (θ s : ℝ) : grazingTilt ν θ ε s ≤ 1 := by
  unfold grazingTilt
  split
  · rename_i h
    have hs := h.1
    exact (div_le_one (by positivity)).mpr
      (Real.rpow_le_rpow hs.le (by linarith) (by positivity))
  exact le_rfl

theorem grazingTilt_limit (ν θ s : ℝ) :
    Tendsto (fun ε => grazingTilt ν θ ε s) (𝓝[>] 0) (𝓝 1) := by
  by_cases h : s ∈ Ioc 0 θ
  · have hs := h.1
    have ht : ContinuousAt (fun ε : ℝ => s^(1+ν) / (s+ε)^(1+ν)) 0 := by
      fun_prop (disch := positivity)
    simpa only [grazingTilt,if_pos h,add_zero,
      div_self (Real.rpow_pos_of_pos hs (1+ν)).ne'] using ht.continuousWithinAt (s := Ioi 0)
      |>.tendsto
  simpa only [grazingTilt,if_neg h] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := 𝓝[>] (0:ℝ)))

theorem grazingTilt_power (hε : 0 < ε) (hs : s ∈ Ioc 0 θ) (ν : ℝ) :
    s^(-1-ν) * grazingTilt ν θ ε s = (s+ε)^(-1-ν) := by
  have hp := hs.1
  rw [grazingTilt,if_pos hs,show -1-ν = -(1+ν) by ring,Real.rpow_neg hp.le,
    Real.rpow_neg (by positivity),← mul_div_assoc,inv_mul_cancel₀ (by positivity),one_div]

namespace PowerAngles

theorem density_measurable (h : PowerAngles b β ν θ c C) (ε : ℝ) :
    Measurable (grazingDensity β ν θ ε) :=
  h.measurable.mul (grazingTilt_measurable _ _ _)

theorem density_bounds (h : PowerAngles b β ν θ c C) (hε : 0 < ε) (hs : s ∈ Ioc 0 θ) :
    c * (s+ε)^(-1-ν) ≤ grazingDensity β ν θ ε s ∧
      grazingDensity β ν θ ε s ≤ C * (s+ε)^(-1-ν) := by
  rw [grazingDensity,← grazingTilt_power hε hs ν,← mul_assoc,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (h.lower s hs) (grazingTilt_pos hε _ _ _).le,
    mul_le_mul_of_nonneg_right (h.upper s hs) (grazingTilt_pos hε _ _ _).le⟩

theorem density_pos (h : PowerAngles b β ν θ c C) (hε : 0 < ε) (hs : s ∈ Ioc 0 θ) :
    0 < grazingDensity β ν θ ε s :=
  (mul_pos h.lower_pos (Real.rpow_pos_of_pos (add_pos hs.1 hε) _)).trans_le
    (h.density_bounds hε hs).1

theorem regular_restrict (h : PowerAngles b β ν θ c C) (hε : 0 < ε) :
    (regularAngles b ν θ ε).restrict (Ioc 0 θ) =
      (volume.restrict (Ioc 0 θ)).withDensity
        (fun s => ENNReal.ofReal (grazingDensity β ν θ ε s)) := by
  rw [regularAngles,restrict_withDensity measurableSet_Ioc,h.marginal,
    ← withDensity_mul _ h.measurable.ennreal_ofReal (grazingTilt_measurable _ _ _).ennreal_ofReal]
  congr 1
  funext s
  exact (ENNReal.ofReal_mul' (grazingTilt_pos hε _ _ _).le).symm

end PowerAngles

end FengWangKac.Boltzmann
